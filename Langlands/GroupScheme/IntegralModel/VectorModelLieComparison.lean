import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent
import Langlands.GroupScheme.IntegralModel.IntegralPointDescent
import Langlands.GroupScheme.Rational.VectorGroupCoordinates
import Langlands.GroupScheme.Rational.VectorPointLieBaseChange
import Langlands.GroupScheme.GaloisPointRational

/-! # Lie lattices of smooth models of vector groups -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme

namespace RelativeRoot

variable {K : Type u} [Field K] {U : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
  (e : ∀ T : Over (Spec (CommRingCat.of K)),
    (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤)))

/-- The coordinates of a rational point in natural vector coordinates, as elements of `K`. -/
def rationalCoordinateVector (g : rationalPoints U) : Fin n → K :=
  fun j => (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((e (Over.mk (𝟙 _)) g).toAdd j)

/-- Every coordinate vector is the coordinate vector of a rational point. -/
theorem exists_rationalCoordinateVector_eq (v : Fin n → K) :
    ∃ g : rationalPoints U, rationalCoordinateVector e g = v := by
  refine ⟨(e (Over.mk (𝟙 _))).symm (Multiplicative.ofAdd fun j =>
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv (v j)), funext fun j => ?_⟩
  simp only [rationalCoordinateVector, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  exact (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id_apply _

theorem rationalCoordinateVector_injective :
    Function.Injective (rationalCoordinateVector e) := by
  intro g h hgh
  apply (e (Over.mk (𝟙 _))).injective
  apply Multiplicative.toAdd.injective
  funext j
  have := congrFun hgh j
  exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective this

variable {e}

/-- Rational coordinates of an extended point in the base-changed coordinates are the images of
the original rational coordinates. -/
theorem rationalCoordinateVector_rationalExtend (he : IsNaturalVectorCoordinates e)
    (L : Type u) [Field L] [Algebra K L] (g : rationalPoints U) :
    rationalCoordinateVector (vectorBaseChangeCoordinates e L) (rationalExtend K L U g) =
      algebraMap K L ∘ rationalCoordinateVector e g := by
  let φ : (Over.map (algebraBaseMap K L)).obj (Over.mk (𝟙 (Spec (CommRingCat.of L)))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
    Over.homMk (algebraBaseMap K L) (by simp)
  have hpt : baseChangePointsEquiv (algebraBaseMap K L) U (Over.mk (𝟙 _))
      (rationalExtend K L U g) = φ ≫ g := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left, Over.comp_left]
    exact rationalExtend_fst K L U g
  funext j
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
    ((e _ (baseChangePointsEquiv (algebraBaseMap K L) U (Over.mk (𝟙 _))
      (rationalExtend K L U g))).toAdd j) = _
  rw [hpt, he _ _ φ]
  exact congrArg (fun q => q.hom ((e (Over.mk (𝟙 _)) g).toAdd j))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L)))

variable [IsAffineHom U.X.hom]

local instance vectorModelLieBaseChangeAffine (L : Type u) [Field L] [Algebra K L] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K L)).obj U).X.hom := by
  change IsAffineHom (pullback.snd U.X.hom (algebraBaseMap K L))
  infer_instance

/-- Lie coordinates of the base change of a tangent vector in the base-changed coordinates are the
images of the original Lie coordinates. -/
theorem vectorLieCoordinates_baseChangeMap (he : IsNaturalVectorCoordinates e)
    (R S : Type u) [CommRing R] [Algebra R K] [CommRing S] (L : Type u) [Field L] [Algebra K L]
    [Algebra S L] (X : GenericLie R U) :
    vectorLieCoordinates (vectorBaseChangeCoordinates e L) he.baseChange (CommAlgCat.of L L)
        (GenericLie.baseChangeMap R S L U X) =
      algebraMap K L ∘ vectorLieCoordinates e he (CommAlgCat.of K K) X := by
  rw [vectorLieCoordinates_baseChange e he L L]
  have hk : Lie.kernelBaseChangeLinearEquiv K L U L (GenericLie.baseChangeMap R S L U X) =
      lieKernelMapLinear U (Algebra.ofId K L) X := by
    rw [GenericLie.baseChangeMap_apply]
    change Additive.ofMul (Lie.kernelBaseChangeEquiv K L U L
      ((Lie.kernelBaseChangeEquiv K L U L).symm _)) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hk]
  exact vectorLieCoordinates_naturality e he (CommAlgCat.ofHom (Algebra.ofId K L)) X

end RelativeRoot

namespace IntegralModel

open RelativeRoot

/-- Retargeting keeps the integral group, hence smoothness. -/
theorem retarget_isSmooth {R L : Type u} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] {H J : GroupScheme (Spec (CommRingCat.of L))}
    (Q : IntegralModel R L J) (e : J ≅ H) (hQ : Q.IsSmooth) : (Q.retarget e).IsSmooth :=
  hQ

section CoordinateLattice

variable {A L : Type u} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
  {W : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom W.X.hom] {n : ℕ}
  {e : ∀ T : Over (Spec (CommRingCat.of L)),
    (T ⟶ W.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
  (he : IsNaturalVectorCoordinates e) (B : (Matrix (Fin n) (Fin n) L)ˣ)

local instance coordinateLatticeVectorAffine :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of L) n).X.hom :=
  vectorGroup_isAffineHom _ n

/-- The vector model of `W` whose integral points are the points with coordinates in the lattice
spanned over `A` by the columns of `B`: the matrix vector model retargeted along the vector-group
isomorphism of the natural coordinates. -/
def coordinateLatticeModel : IntegralModel A L W :=
  (matrixVector A L n B).retarget (vectorGroupIso e he).symm

omit [IsAffineHom W.X.hom] in
theorem coordinateLatticeModel_isSmooth :
    IsSmooth (coordinateLatticeModel (A := A) (L := L) (W := W) he B) :=
  retarget_isSmooth _ _ (matrixVector_isSmooth A L n B)

omit [IsAffineHom W.X.hom] in
theorem coordinateLatticeModel_mem_integralPoints (g : rationalPoints W) :
    g ∈ (coordinateLatticeModel (A := A) he B).integralPoints ↔
      ∃ c : Fin n → A, rationalCoordinateVector e g =
        (B : Matrix (Fin n) (Fin n) L) *ᵥ (algebraMap A L ∘ c) := by
  have hc : rationalPoints.map (vectorGroupIso e he).symm.hom
      (rationalPoints.map (vectorGroupIso e he).hom g) = g := by
    simp only [Iso.symm_hom, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  have hc' : ∀ h, rationalPoints.map (vectorGroupIso e he).hom
      (rationalPoints.map (vectorGroupIso e he).symm.hom h) = h := by
    intro h
    simp only [Iso.symm_hom, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hcoord : rationalCoordinateVector e g =
      (VectorGroup.sectionCoordinates (CommRingCat.of L) n
        (rationalPoints.map (vectorGroupIso e he).hom g)).toAdd := by
    funext j
    rw [VectorGroup.sectionCoordinates_apply, rationalPoints.map_apply,
      coordinates_comp_vectorGroupIso_hom]
    rfl
  rw [coordinateLatticeModel, retarget_integralPoints, hcoord]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [hc']
    exact (matrixVector_mem_integralPoints A L n B h).1 hh
  · intro hg
    exact ⟨_, (matrixVector_mem_integralPoints A L n B _).2 hg, hc⟩

theorem coordinateLatticeModel_mem_lieLattice (Y : GenericLie A W) :
    Y ∈ (coordinateLatticeModel (A := A) he B).lieLattice ↔
      ∃ c : Fin n → A, vectorLieCoordinates e he (CommAlgCat.of L L) Y =
        (B : Matrix (Fin n) (Fin n) L) *ᵥ (algebraMap A L ∘ c) := by
  have hcoord : vectorLieCoordinates e he (CommAlgCat.of L L) Y =
      vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of L) n)
        VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of L L)
        (GenericLie.map A (vectorGroupIso e he).hom Y) := by
    funext j
    change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
      ((e _ (Additive.toMul Y).val).toAdd j)).snd =
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).hom
      ((VectorGroup.coordinates (CommRingCat.of L) n _
        ((Additive.toMul Y).val ≫ (vectorGroupIso e he).hom.hom.hom)).toAdd j)).snd
    rw [coordinates_comp_vectorGroupIso_hom]
  rw [coordinateLatticeModel, lieLattice_retarget, hcoord]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    rw [← GenericLie.map_comp, Iso.symm_hom, Iso.inv_hom_id, GenericLie.map_id]
    exact (matrixVector_mem_lieLattice_iff B Z).1 hZ
  · intro hY
    refine ⟨_, (matrixVector_mem_lieLattice_iff B _).2 hY, ?_⟩
    rw [← GenericLie.map_comp, Iso.symm_hom, Iso.hom_inv_id, GenericLie.map_id]

end CoordinateLattice

section Comparison

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (A L : Type u) [CommRing A] [IsDomain A] [Field L] [Algebra R A] [Algebra A L]
  [IsFractionRing A L] [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
  {U : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom U.X.hom] {n : ℕ}
  {e : ∀ T : Over (Spec (CommRingCat.of K)),
    (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
  (he : IsNaturalVectorCoordinates e)

local instance comparisonBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K L)).obj U).X.hom := by
  change IsAffineHom (pullback.snd U.X.hom (algebraBaseMap K L))
  infer_instance

/-- **The Lie lattice of a smooth model of a vector group.** Let `M` be a smooth model over `R`
of a group `U` with natural vector coordinates, and let `(A, L)` extend `(R, K)` with
`A ∩ K = R`, over which homomorphisms of generic fibres preserving integral points extend to
smooth models. If the integral points over `A` of the base change of `M` are the points whose
coordinates lie in the lattice spanned over `A` by the columns of an invertible matrix, then
a tangent vector of `U` lies in the Lie lattice of `M` exactly when its Lie coordinates are the
coordinates of an integral point of `M`. -/
theorem mem_lieLattice_iff_rationalCoordinateVector
    (hintersection : ∀ x : K,
      algebraMap K L x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap R K))
    (hext : HasSmoothHomExtension (R := A) (L := L))
    (M : IntegralModel R K U) (hM : M.IsSmooth) (B : (Matrix (Fin n) (Fin n) L)ˣ)
    (hB : ∀ g, g ∈ (M.baseChange A L).integralPoints ↔
      ∃ c : Fin n → A, rationalCoordinateVector (vectorBaseChangeCoordinates e L) g =
        (B : Matrix (Fin n) (Fin n) L) *ᵥ (algebraMap A L ∘ c))
    (X : GenericLie R U) :
    X ∈ M.lieLattice ↔ ∃ g ∈ M.integralPoints,
      vectorLieCoordinates e he (CommAlgCat.of K K) X = rationalCoordinateVector e g := by
  have hpts : (coordinateLatticeModel (A := A) he.baseChange B).integralPoints =
      (M.baseChange A L).integralPoints := by
    ext g
    rw [coordinateLatticeModel_mem_integralPoints, hB]
  have hLie : (M.baseChange A L).lieLattice =
      (coordinateLatticeModel (A := A) he.baseChange B).lieLattice :=
    lieLattice_eq_of_integralPoints_eq hext (M.isSmooth_baseChange A L hM)
      (coordinateLatticeModel_isSmooth _ _) hpts.symm
  obtain ⟨g, hg⟩ := exists_rationalCoordinateVector_eq e
    (vectorLieCoordinates e he (CommAlgCat.of K K) X)
  have key : X ∈ M.lieLattice ↔ g ∈ M.integralPoints := by
    rw [← M.mem_integralPoints_rationalExtend_iff A L hintersection g, hB,
      rationalCoordinateVector_rationalExtend he L g, hg]
    rw [← vectorLieCoordinates_baseChangeMap he R A L X]
    rw [← coordinateLatticeModel_mem_lieLattice he.baseChange B, ← hLie]
    exact ⟨M.baseChangeMap_mem_lieLattice A L,
      M.mem_lieLattice_of_baseChangeMap_mem_of_range_iff A L hintersection X⟩
  constructor
  · intro hX
    exact ⟨g, key.1 hX, hg.symm⟩
  · rintro ⟨g', hg', hX⟩
    have : g' = g := rationalCoordinateVector_injective e (hX.symm.trans hg.symm)
    exact key.2 (this ▸ hg')

end Comparison

/-- A lattice in `Kⁿ` over a principal ideal domain `R` with fraction field `K` is the set of
`R`-combinations of the columns of an invertible matrix. -/
theorem exists_matrix_of_isLattice {R K : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
    (Λ : Submodule R (Fin n → K)) [Submodule.IsLattice K Λ] :
    ∃ B : (Matrix (Fin n) (Fin n) K)ˣ, ∀ v, v ∈ Λ ↔
      ∃ c : Fin n → R, v = (B : Matrix (Fin n) (Fin n) K) *ᵥ (algebraMap R K ∘ c) := by
  have : Module.IsTorsionFree R K := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact IsFractionRing.injective R K
  let b0 := Module.Free.chooseBasis R Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R Λ) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Submodule.IsLattice.finrank_of_pi K Λ,
      Fintype.card_fin]
  let b : Module.Basis (Fin n) R Λ := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let bK := b.extendOfIsLattice K
  let B : Matrix (Fin n) (Fin n) K := (Pi.basisFun K (Fin n)).toMatrix bK
  let B' : Matrix (Fin n) (Fin n) K := bK.toMatrix (Pi.basisFun K (Fin n))
  refine ⟨⟨B, B', Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩, fun v => ?_⟩
  have hmul : ∀ c : Fin n → R, (B *ᵥ (algebraMap R K ∘ c)) =
      ∑ j, c j • ((b j : Λ) : Fin n → K) := by
    intro c
    funext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbK : bK j = ((b j : Λ) : Fin n → K) := Module.Basis.extendOfIsLattice_apply K b j
    simp only [B, Module.Basis.toMatrix_apply, Pi.basisFun_repr, hbK, Function.comp_apply,
      Pi.smul_apply]
    rw [Algebra.smul_def, mul_comm]
  change v ∈ Λ ↔ ∃ c : Fin n → R, v = B *ᵥ (algebraMap R K ∘ c)
  constructor
  · intro hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    rw [hmul]
    have h := b.sum_repr ⟨v, hv⟩
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    exact h'.symm
  · rintro ⟨c, rfl⟩
    rw [hmul]
    exact Λ.sum_mem fun j _ => Λ.smul_mem _ (b j).2

end IntegralModel

end Langlands.GroupScheme
