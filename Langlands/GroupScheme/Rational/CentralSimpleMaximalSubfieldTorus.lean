import Langlands.Algebra.ReducedNormSubfield
import Langlands.GroupScheme.CentralSimpleNormOneSplitting
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.Torus.Integral
import Langlands.GroupScheme.Torus.UnipotentQuotientClosed
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Absolute.SolvableUnipotentKernelAssembly
import Langlands.GroupScheme.Absolute.KernelMaximalTorusUnipotent
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.GroupScheme.Reductive.SpecialLinearRoots
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt

/-! # The norm-one torus of a maximal subfield -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.CentralSimpleUnits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {K L A : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

private def subfieldTensorMap (emb : L →ₐ[K] A) (R : Type u) [CommRing R] [Algebra K R] :
    L ⊗[K] R →ₐ[K] R ⊗[K] A :=
  (Algebra.TensorProduct.map (AlgHom.id K R) emb).comp
    (Algebra.TensorProduct.comm K L R).toAlgHom

omit [FiniteDimensional K L] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] in
private theorem subfieldTensorMap_tmul (emb : L →ₐ[K] A)
    (R : Type u) [CommRing R] [Algebra K R] (x : L) (y : R) :
    subfieldTensorMap emb R (x ⊗ₜ[K] y) = y ⊗ₜ[K] emb x := by
  simp [subfieldTensorMap]

omit [FiniteDimensional K L] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] in
private theorem subfieldTensorMap_natural (emb : L →ₐ[K] A)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) :
    (subfieldTensorMap emb S).comp (Algebra.TensorProduct.lTensor (S := K) L f) =
      (Algebra.TensorProduct.map f (AlgHom.id K A)).comp (subfieldTensorMap emb R) := by
  ext <;> simp [subfieldTensorMap]

private def subfieldUnitPoints (emb : L →ₐ[K] A) (U : Over (Spec (CommRingCat.of K))) :
    (U ⟶ (WeilGm.groupScheme (CommRingCat.of K) L).X) →* (U ⟶ (groupScheme K A).X) :=
  (FiniteAlgebraUnits.pointsEquiv (Module.finBasis K A) U).symm.toMonoidHom.comp
    ((Units.map (subfieldTensorMap emb ((algΓ (CommRingCat.of K)).obj U).unop).toMonoidHom).comp
      (WeilGm.pointsEquiv (CommRingCat.of K) L U).toMonoidHom)

omit [Algebra.IsCentral K A] in
private theorem subfieldUnitPoints_value (emb : L →ₐ[K] A) (U : Over (Spec (CommRingCat.of K)))
    (x : U ⟶ (WeilGm.groupScheme (CommRingCat.of K) L).X) :
    FiniteAlgebraUnits.pointsEquiv (Module.finBasis K A) U (subfieldUnitPoints emb U x) =
      Units.map (subfieldTensorMap emb ((algΓ (CommRingCat.of K)).obj U).unop).toMonoidHom
        (WeilGm.pointsEquiv (CommRingCat.of K) L U x) :=
  (FiniteAlgebraUnits.pointsEquiv (Module.finBasis K A) U).apply_symm_apply _

omit [Algebra.IsCentral K A] in
private theorem subfieldUnitPoints_natural (emb : L →ₐ[K] A)
    {U V : Over (Spec (CommRingCat.of K))} (f : V ⟶ U)
    (x : U ⟶ (WeilGm.groupScheme (CommRingCat.of K) L).X) :
    subfieldUnitPoints emb V (f ≫ x) = f ≫ subfieldUnitPoints emb U x := by
  apply (FiniteAlgebraUnits.pointsEquiv (Module.finBasis K A) V).injective
  rw [subfieldUnitPoints_value, FiniteAlgebraUnits.pointsEquiv_naturality,
    subfieldUnitPoints_value, WeilGm.pointsEquiv_naturality]
  apply Units.ext
  exact congrArg (fun g => g (WeilGm.pointsEquiv (CommRingCat.of K) L U x).val)
    (subfieldTensorMap_natural emb ((algΓ (CommRingCat.of K)).map f).unop.hom)

/-- The field embedding induces a homomorphism from the actual Weil restriction of
`G_m` into the algebra-unit group. -/
def subfieldUnitHom (emb : L →ₐ[K] A) :
    WeilGm.groupScheme (CommRingCat.of K) L ⟶ groupScheme K A :=
  homOfPoints (subfieldUnitPoints emb) (subfieldUnitPoints_natural emb)

instance subfieldUnitHom_mono (emb : L →ₐ[K] A) : Mono (subfieldUnitHom emb).hom.hom := by
  constructor
  intro U f g h
  simp only [subfieldUnitHom, comp_homOfPoints] at h
  let R := ((algΓ (CommRingCat.of K)).obj U).unop
  apply (WeilGm.pointsEquiv (CommRingCat.of K) L U).injective
  apply Units.ext
  have ht : Function.Injective (subfieldTensorMap emb R) := by
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K R) emb) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := R) emb.toLinearMap emb.injective
    exact hinj.comp (Algebra.TensorProduct.comm K L R).injective
  apply ht
  have hval := congrArg (fun z =>
    (FiniteAlgebraUnits.pointsEquiv (Module.finBasis K A) U z).val) h
  rw [subfieldUnitPoints_value, subfieldUnitPoints_value] at hval
  exact hval

private theorem reducedNorm_subfieldTensorMap_base (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) (x : L ⊗[K] K) :
    reducedNorm K A K (subfieldTensorMap emb K x) = Langlands.Algebra.tensorNorm K L K x := by
  let y := Algebra.TensorProduct.rid K L L x
  have hx : x = y ⊗ₜ[K] (1 : K) :=
    (Algebra.TensorProduct.rid K L L).symm_apply_apply x |>.symm
  rw [hx, subfieldTensorMap_tmul, reducedNorm_eq_field_norm K A emb hdeg,
    Langlands.Algebra.tensorNorm_tmul]
  simpa using Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K L) ((1 : K) ⊗ₜ[K] y)

private theorem reducedNorm_subfieldTensorMap_of_coeffIso (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) (R : Type u) [CommRing R] [Algebra K R]
    (e : R ≃ₐ[K] K) (x : L ⊗[K] R) :
    reducedNorm K A R (subfieldTensorMap emb R x) = Langlands.Algebra.tensorNorm K L R x := by
  apply e.injective
  change e.toAlgHom (reducedNorm K A R (subfieldTensorMap emb R x)) =
    e.toAlgHom (Langlands.Algebra.tensorNorm K L R x)
  rw [← reducedNorm_naturality K A e.toAlgHom,
    ← Langlands.Algebra.tensorNorm_naturality e.toAlgHom]
  have h := congrArg (fun f => f x) (subfieldTensorMap_natural emb e.toAlgHom)
  change subfieldTensorMap emb K (Algebra.TensorProduct.lTensor (S := K) L e.toAlgHom x) =
    Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K A) (subfieldTensorMap emb R x) at h
  rw [← h]
  exact reducedNorm_subfieldTensorMap_base emb hdeg _

private def rationalSectionsAlgEquiv (K : Type u) [Field K] :
    ((algΓ (CommRingCat.of K)).obj (Over.mk (𝟙 (Spec (CommRingCat.of K))))).unop ≃ₐ[K] K where
  __ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  commutes' k := by
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      ((𝟙 (Spec (CommRingCat.of K)) : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k)) = k
    rw [Scheme.Hom.id_appTop]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id k

/-- The norm character on the embedded group of units is the field norm when the
subfield has the reduced degree of the central simple algebra. -/
theorem subfieldUnitHom_comp_reducedNormHom [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) :
    subfieldUnitHom emb ≫ reducedNormHom K A = WeilGm.norm (CommRingCat.of K) L := by
  let W := WeilGm.groupScheme (CommRingCat.of K) L
  have hT := WeilGm.isTorus_of_finite_separable K L
  let : IsIntegral W.X.left := hT.isIntegral
  let : IsSeparated (Gm (Spec (CommRingCat.of K))).X.hom := inferInstance
  have hsplit : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap K L)).obj W) :=
    IsSplitTorus.of_iso (WeilGm.separableEmbeddingIso K L L (fun x => Normal.splits (inferInstance : Normal K L) x))
      (isSplitTorus_splitTorus _)
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange W hsplit)
  intro x
  let U := Over.mk (𝟙 (Spec (CommRingCat.of K)))
  change x ≫ (subfieldUnitHom emb).hom.hom ≫ (reducedNormHom K A).hom.hom =
    x ≫ (WeilGm.norm (CommRingCat.of K) L).hom.hom
  rw [← Category.assoc, subfieldUnitHom, comp_homOfPoints]
  apply (Gm.pointsEquiv _ U).injective
  rw [reducedNormHom_points, WeilGm.norm_points, subfieldUnitPoints_value]
  apply Units.ext
  exact reducedNorm_subfieldTensorMap_of_coeffIso emb hdeg _ (rationalSectionsAlgEquiv K) _

private theorem subfieldNormOneImage_le [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) :
    SubgroupFunctor.range (WeilGm.normOneι (CommRingCat.of K) L ≫ subfieldUnitHom emb) ≤
      SubgroupFunctor.range (normOneι K A) := by
  apply range_le_kernelι_of_comp_eq_zero _ (reducedNormHom K A)
  rw [Category.assoc, subfieldUnitHom_comp_reducedNormHom emb hdeg]
  exact kernelι_comp_eq_zero _

private theorem normOneRepresented (K A : Type u) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] :
    (SubgroupFunctor.range (normOneι K A)).IsRepresentedBy (normOneι K A) :=
  ⟨inferInstanceAs (Mono (kernelι (reducedNormHom K A)).hom.hom), rfl⟩

/-- The induced embedding of the norm-one torus in the reduced-norm-one group. -/
def subfieldNormOneHom [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) :
    WeilGm.normOne (CommRingCat.of K) L ⟶ normOne K A :=
  (normOneRepresented K A).factorHom _ (subfieldNormOneImage_le emb hdeg)

theorem subfieldNormOneHom_comp [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) :
    subfieldNormOneHom emb hdeg ≫ normOneι K A =
      WeilGm.normOneι (CommRingCat.of K) L ≫ subfieldUnitHom emb :=
  (normOneRepresented K A).factorHom_comp _ (subfieldNormOneImage_le emb hdeg)

theorem subfieldNormOneHom_closed [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A) :
    IsClosedSubgroup (subfieldNormOneHom emb hdeg) := by
  have hT := WeilGm.normOne_isTorus_of_finite_separable K L
  let : IsAffineHom (WeilGm.normOne (CommRingCat.of K) L).X.hom :=
    hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffineHom (normOne K A).X.hom := inferInstance
  let : Mono (WeilGm.normOneι (CommRingCat.of K) L).hom.hom := inferInstanceAs
    (Mono (kernelι (WeilGm.norm (CommRingCat.of K) L)).hom.hom)
  let : Mono (subfieldNormOneHom emb hdeg).hom.hom := by
    exact mono_of_mono_fac (by
      simpa only [Grp.comp_hom_hom] using
        congrArg (fun z => z.hom.hom) (subfieldNormOneHom_comp emb hdeg))
  exact hT.isClosedSubgroup_of_mono _

private theorem specialLinear_splitRank (E : Type u) [Field E] (d : ℕ) (hd : 0 < d) :
    splitRank (SpecialLinear.groupScheme (Fin d) (CommRingCat.of E)) = ((d - 1 : ℕ) : ℕ∞) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let H := SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of E)
  let Q := splitTorus.commGroupScheme (Spec (CommRingCat.of E)) (ULift.{u} (Fin n))
  let i : Q.toGrp ⟶ H := SpecialLinear.FinSucc.diagonalTorus n (CommRingCat.of E)
  have hH := SpecialLinear.isConnectedReductive E (Fin (n + 1)) 0
  have hi := (SpecialLinear.FinSucc.isMaximalTorus_diagonalTorus n E).isMaximalSplitTorus
    (SpecialLinear.FinSucc.isSplitTorus_diagonalTorus n E)
  have h := (maximalSplitTorusConjugacy E H hH).2 Q i hi (ULift.{u} (Fin n)) (Iso.refl _)
  simpa using h.symm

/-- A reduced-degree Galois subfield that splits the algebra supplies an actual maximal
norm-one torus. The same field splits this torus. -/
theorem subfieldNormOneHom_maximal [Infinite K] [IsGalois K L] (emb : L →ₐ[K] A)
    (hdeg : Module.finrank K L = reducedDegree K A)
    (chart : L ⊗[K] A ≃ₐ[L] Matrix (Fin (reducedDegree K A)) (Fin (reducedDegree K A)) L) :
    IsMaximalTorus (T := WeilGm.normOneCommGroupScheme (CommRingCat.of K) L)
      (subfieldNormOneHom emb hdeg) := by
  let E := AlgebraicClosure L
  let : Algebra K E := inferInstanceAs (Algebra K (AlgebraicClosure L))
  let : IsScalarTower K L E := inferInstanceAs (IsScalarTower K L (AlgebraicClosure L))
  let H := normOne K A
  let SL := WeilGm.normOneCommGroupScheme (CommRingCat.of K) L
  let j : SL.toGrp ⟶ H := subfieldNormOneHom emb hdeg
  let B := GroupScheme.baseChange (algebraBaseMap K E)
  let S_E := (CommGroupScheme.baseChange (algebraBaseMap K E)).obj SL
  let jE : S_E.toGrp ⟶ B.obj H := B.map j
  let chartE := Langlands.ReducedNorm.extendSplittingChart chart E
  let G_E := SpecialLinear.groupScheme (Fin (reducedDegree K A)) (CommRingCat.of E)
  let z : B.obj H ≅ G_E := Splitting.splittingIso K A chartE
  let : Nonempty (Fin (reducedDegree K A)) := ⟨⟨0, reducedDegree_pos K A⟩⟩
  let j₀ : Fin (reducedDegree K A) := ⟨0, reducedDegree_pos K A⟩
  have hHE : IsConnectedReductive (B.obj H) :=
    (SpecialLinear.isConnectedReductive E _ j₀).of_iso z
  have hH := IsConnectedReductive.of_fieldExtension (K := E) hHE
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  have hT : IsTorus SL.toGrp := WeilGm.normOne_isTorus_of_finite_separable K L
  have hc : IsClosedSubgroup j := subfieldNormOneHom_closed emb hdeg
  let τ₀ : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  let I := {τ : L →ₐ[K] E // τ ≠ τ₀}
  let eT : S_E.toGrp ≅ splitTorus (Spec (CommRingCat.of E)) I :=
    WeilGm.normOneSeparableEmbeddingIso K L E (fun _ => IsAlgClosed.splits _) τ₀
  have hEsplit : IsSplitTorus S_E.toGrp := IsSplitTorus.of_iso eT (isSplitTorus_splitTorus I)
  have hErank : splitRank (B.obj H) ≤ Nat.card I := by
    rw [splitRank_eq_of_iso z, specialLinear_splitRank E _ (reducedDegree_pos K A),
      WeilGm.normOneSeparableEmbedding_card K L E (fun _ => IsAlgClosed.splits _) τ₀, hdeg]
  have hEsub : IsSplitSubtorus jE := ⟨hEsplit, hc.baseChange _⟩
  exact (maximalTorusBaseChange K E H SL j hT hc).mpr
    ((hEsub.isMaximalSplitTorus_of_splitRank_le I eT hErank).isMaximalTorus
      (toriAreSplit_of_isSepClosed E))

/-- The norm-one torus of a Galois subfield of reduced degree is a maximal torus of
an actual reduced-norm-one group when the subfield splits the algebra. -/
def CentralSimpleMaximalSubfieldTorusStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Infinite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (A : Type u) [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    (emb : L →ₐ[K] A) (hdeg : Module.finrank K L = reducedDegree K A),
    Nonempty (L ⊗[K] A ≃ₐ[L] Matrix (Fin (reducedDegree K A)) (Fin (reducedDegree K A)) L) →
      IsMaximalTorus (T := WeilGm.normOneCommGroupScheme (CommRingCat.of K) L)
          (subfieldNormOneHom emb hdeg) ∧
        IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap K L)).obj
          (WeilGm.normOne (CommRingCat.of K) L))

theorem centralSimpleMaximalSubfieldTorus : CentralSimpleMaximalSubfieldTorusStatement.{u} := by
  intro K L _ _ _ _ _ _ A _ _ _ _ _ emb hdeg ⟨chart⟩
  let : Finite {τ : L →ₐ[K] L // τ ≠ AlgHom.id K L} := Subtype.finite
  exact ⟨subfieldNormOneHom_maximal emb hdeg chart,
    IsSplitTorus.of_iso
      (WeilGm.normOneSeparableEmbeddingIso K L L
        (fun x => Normal.splits (inferInstance : Normal K L) x) (AlgHom.id K L))
      (isSplitTorus_splitTorus _)⟩

end Langlands.GroupScheme.CentralSimpleUnits
