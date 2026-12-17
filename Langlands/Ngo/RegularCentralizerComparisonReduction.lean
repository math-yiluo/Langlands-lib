import Langlands.Ngo.RegularCentralizerComparison
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularProof
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.ToralCentralizerProof
import Langlands.Ngo.LieOrbitDominance
import Langlands.Ngo.LieRegularSemisimple
import Langlands.GroupScheme.SectionExtensionEquivarianceProof
import Langlands.GroupScheme.Absolute.SolvableSemisimpleCentralizer.DerivedStages
import Langlands.Ngo.RootDiscriminantNonzero
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The split comparison from regular orbits and toral centralizers -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

private theorem lieNormal (p : SplitPinning G) :
    IsIntegral (Lie.vectorScheme G).left ∧ IsLocallyNoetherian (Lie.vectorScheme G).left ∧
      IsIntegrallyClosed Γ((Lie.vectorScheme G).left, ⊤) := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : Module.Finite k (Lie.identityCotangent G) := Lie.finite_identityCotangent G
  let e := (SymmetricAlgebra.equivMvPolynomial
    (Module.Free.chooseBasis k (Lie.identityCotangent G))).toRingEquiv
  have : IsDomain (Lie.functionAlgebra G) := e.toMulEquiv.isDomain
  have : IsNoetherianRing (Lie.functionAlgebra G) := isNoetherianRing_of_ringEquiv _ e.symm
  have : IsIntegrallyClosed (Lie.functionAlgebra G) := IsIntegrallyClosed.of_equiv e.symm
  let A := CommRingCat.of (Lie.functionAlgebra G)
  change IsIntegral (Spec A) ∧ IsLocallyNoetherian (Spec A) ∧ IsIntegrallyClosed Γ(Spec A, ⊤)
  exact ⟨inferInstance, inferInstance, IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv⟩

private theorem dominantSpec {A B : CommRingCat.{u}} [IsDomain A]
    (f : A ⟶ B) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map f) := by
  rw [isSchemeTheoreticallyDominant_iff_isDominant]
  apply isDominant_of_of_appTop_injective
  have h : Function.Injective ((Spec.map f).appTop ≫ (Scheme.ΓSpecIso B).hom) := by
    rw [Scheme.ΓSpecIso_naturality]
    exact hf.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).1
  exact fun _ _ he => h (congrArg (Scheme.ΓSpecIso B).hom he)

private theorem algebraicClosurePoint (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [IsDomain A] : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (c : A →ₐ[k] K), Function.Injective c := by
  let K := AlgebraicClosure (FractionRing A)
  refine ⟨K, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom k A K, ?_⟩
  change Function.Injective (algebraMap A K)
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
  exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)

private theorem geometricGenericPoint (p : SplitPinning G) (hc : GoodCharacteristic k p.base) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (c : toralInvariants k p.rootDatum →ₐ[k] K),
      IsUnit (c (rootDiscriminant k p.rootDatum)) ∧
      IsSchemeTheoreticallyDominant (toralBasePoints k p.rootDatum K c).left ∧
      QuasiCompact (toralBasePoints k p.rootDatum K c).left := by
  have : IsDomain (toralAlgebra k (characterLattice p.torus)) := symmetricAlgebra_domain_over_field k _
  obtain ⟨K, _, _, _, c, hi⟩ := algebraicClosurePoint k (toralInvariants k p.rootDatum)
  refine ⟨K, inferInstance, inferInstance, inferInstance, c, ?_, ?_, ?_⟩
  · apply isUnit_iff_ne_zero.mpr
    exact fun h => rootDiscriminant_ne_zero_of_goodCharacteristic hc (hi (h.trans (map_zero c).symm))
  · exact dominantSpec (CommRingCat.ofHom c.toRingHom) hi
  · change QuasiCompact (Spec.map (CommRingCat.ofHom c.toRingHom))
    infer_instance

private theorem commute_fibre {S : Scheme.{u}} {H : GroupScheme S} {Z C T : Over S}
    [IsSeparated Z.hom] (b : SchemeAction H Z) (ε : C ⟶ Z) (c : T ⟶ C)
    (h : ∀ g g' : T ⟶ H.X, b.act g (c ≫ ε) = c ≫ ε → b.act g' (c ≫ ε) = c ≫ ε →
      Commute g g') (x y : Over.mk c.left ⟶ (fibreGroup b ε).X) : x * y = y * x := by
  let i := (fibreInclusion b ε).hom.hom
  have : Mono i := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  let U := Over.mk c.left
  let a : T ≅ (Over.map C.hom).obj U := Over.isoMk (Iso.refl _) c.w
  have ha : a.hom ≫ basePoint U = c := by ext1; exact Category.id_comp _
  let e := baseChangePointsEquiv C.hom H U
  have hfix (z : U ⟶ (fibreGroup b ε).X) :
      b.act (a.hom ≫ e (z ≫ i)) (c ≫ ε) = c ≫ ε := by
    have hz := (mem_range_fibreInclusion_iff b ε U (z ≫ i)).mp ⟨z, rfl⟩
    have he := congrArg (a.hom ≫ ·) hz
    rw [b.naturality, ← Category.assoc, ha] at he
    exact he
  apply (cancel_mono i).mp
  apply e.injective
  apply (cancel_epi a.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, map_mul, map_mul, MonObj.comp_mul, MonObj.comp_mul]
  exact (h _ _ (hfix x) (hfix y)).eq

private theorem commutativeFibre {S : Scheme.{u}} {H : GroupScheme S} {Z C : Over S}
    [IsSeparated Z.hom] [IsAffineHom H.X.hom] (b : SchemeAction H Z) (ε : C ⟶ Z)
    [Smooth (fibreGroup b ε).X.hom] {K : Type u} [Field K] [IsAlgClosed K]
    (j : Spec (CommRingCat.of K) ⟶ S) (c : Over.mk j ⟶ C)
    (h : ∀ g g' : Over.mk j ⟶ H.X, b.act g (c ≫ ε) = c ≫ ε → b.act g' (c ≫ ε) = c ≫ ε →
      Commute g g') : IsCommMonObj ((baseChange c.left).obj (fibreGroup b ε)).X := by
  have : IsAffineHom (stabilizerGroup b).X.hom := isAffineHom_stabilizerGroup b
  have : IsAffineHom (fibreGroup b ε).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (stabilizerGroup b).X.hom ε.left) inferInstance
  have : IsAffineHom ((baseChange c.left).obj (fibreGroup b ε)).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (fibreGroup b ε).X.hom c.left) inferInstance
  have : Smooth ((baseChange c.left).obj (fibreGroup b ε)).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (fibreGroup b ε).X.hom c.left))
  apply SemisimpleCentralizer.isCommMonObj_of_commuting_points
  intro x y
  apply (baseChangeBasePointsEquiv c.left (fibreGroup b ε)).injective
  rw [map_mul, map_mul]
  exact commute_fibre b ε c h _ _

private theorem genericCommutativity
    (hrs : LieRegularSemisimpleStatement.{u}) (ht : ToralCentralizerStatement.{u})
    {p : SplitPinning G} (hc : GoodCharacteristic k p.base)
    {b : SchemeAction G (Lie.vectorScheme G)} (hb : Lie.RepresentsAdjoint G b)
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (hχ : IsCharacteristicMap p χ)
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G} (hε : IsKostantSection p χ ε)
    (ho : SmoothSectionOrbit b ε (lieRegular p b)) {K : Type u} [Field K]
    [Algebra k K] [IsAlgClosed K] (c : toralInvariants k p.rootDatum →ₐ[k] K)
    (hu : IsUnit (c (rootDiscriminant k p.rootDatum))) :
    IsCommMonObj ((baseChange (toralBasePoints k p.rootDatum K c).left).obj
      (fibreGroup b ε)).X := by
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  have : Smooth (fibreGroup b ε).X.hom :=
    smooth_sectionStabilizer b χ ε (hχ.adjoint_hom b hb) hε.1 ho.smooth
  apply commutativeFibre b ε (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (toralBasePoints k p.rootDatum K c)
  obtain ⟨x, hx⟩ := (Lie.vectorPoints G K).surjective (toralBasePoints k p.rootDatum K c ≫ ε)
  have hxχ : Lie.vectorPoints G K x ≫ χ = toralBasePoints k p.rootDatum K c := by
    rw [hx, Category.assoc, hε.1, Category.comp_id]
  intro g g' hg hg'
  have hf (a : Lie.AffinePoints G K)
      (ha : b.act a (toralBasePoints k p.rootDatum K c ≫ ε) =
        toralBasePoints k p.rootDatum K c ≫ ε) : adjoint G K a x = x := by
    apply (Lie.vectorPoints G K).injective
    rw [← hb K a x, hx, ha]
  exact hrs.commute ht hc hχ hu hxχ (hf g hg) (hf g' hg')

/-- The regular orbit, the codimension bound and the description of regular
semisimple centralizers imply the split comparison. -/
theorem regularCentralizerComparison_of_inputs (ho : RegularOrbitStatement.{u})
    (hr : LieRegularStatement.{u}) (hrs : LieRegularSemisimpleStatement.{u})
    (ht : ToralCentralizerStatement.{u}) : RegularCentralizerComparisonStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε
  obtain ⟨hi, hn, hic⟩ := lieNormal p
  have : IsAffine (Lie.vectorScheme G).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Lie.functionAlgebra G))))
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  have : IsAffineHom (toralBase k p.rootDatum).hom := by
    unfold toralBase
    infer_instance
  have horb := (ho k G p hc b hb χ hχ ε hε).2
  obtain ⟨K, _, _, _, c, hu, hd, hqc⟩ := geometricGenericPoint p hc
  have hcomm := genericCommutativity hrs ht hc hb hχ hε horb c hu
  let j := (toralBasePoints k p.rootDatum K c).left
  let U := lieRegular p b
  have hsm := horb.smooth
  obtain ⟨htop, hs, hsur⟩ := horb
  let q := liftToOpen U (sectionOrbit b ε) htop
  have : IsSeparated (openSubscheme U).hom :=
    inferInstanceAs (IsSeparated (U.ι ≫ (Lie.vectorScheme G).hom))
  have : QuasiCompact q.left := sectionOrbit_quasiCompact_of_affine (H := G) q
  have : IsOpenImmersion (openSubschemeι U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have he := liftToOpen_comp U (sectionOrbit b ε) htop
  have hinv := hχ.adjoint_hom b hb
  obtain ⟨hJ, hcJ, hI, hcI, _⟩ :=
    sectionStabilizerComparison b χ ε (openSubschemeι U) q hinv hε.1 he j hcomm
  refine ⟨hJ, hcJ, hI, hcI, sectionStabilizerExtension b χ ε U q hinv hε.1 he ?_ j hcomm, ?_⟩
  · exact fun x hx => le_trans (by decide : (2 : WithBot ℕ∞) ≤ 3) ((hr k G p hc b hb).2.2 x hx)
  · have : Smooth G.X.hom := p.isConnectedReductive.smooth
    have : QuasiCompact (sectionOrbit b ε).left :=
      sectionOrbit_quasiCompact_of_affine (H := G) (sectionOrbit b ε)
    have := sectionOrbit_dominant_of_integral b χ ε hsm
    exact sectionExtensionEquivariance b χ ε U hinv hε.1 htop

theorem regularCentralizerComparison : RegularCentralizerComparisonStatement.{u} :=
  regularCentralizerComparison_of_inputs regularOrbit lieRegularStatement lieRegularSemisimpleProof
    toralCentralizer

end Langlands.Ngo
