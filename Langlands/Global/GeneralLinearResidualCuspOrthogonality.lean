import Langlands.Automorphic.GeneralLinearCanonicalCuspidalFormClassProof
import Langlands.Automorphic.GeneralLinearCuspidalFormClassDerivativeProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing
import Langlands.Automorphic.CuspidalInvariantPairingCriterion
import Langlands.Automorphic.CuspidalConjugateRealization
import Langlands.Automorphic.ContragredientUniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Orthogonality of different cuspidal classes on the norm-one quotient -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme AdelicGroupPoints GeneralLinearGroupPoints RestrictionSplitCentre PositiveRealTorus
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Automorphic.RealizationSummand
open CuspidalPairPoles (IsTrivialOnSplitCentre)
variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
local notation "n" => (r + 1)
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "T₀" => canonicalTorus F G
local notation "i₀" => canonicalComponent F G
local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) _
local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin n) _
local instance : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
local instance (R : OperatorRealization F (r + 1)) : AddCommGroup R.Space := Submodule.addCommGroup _

variable (R S : CuspidalOperatorRealization F r)
section Pairing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : R.Space →ₗ[ℂ] E) (v : S.Space →ₗ[ℂ] E)

/-- Bilinear form on the conjugate source and the target induced by two class maps. -/
def mixedClassPairing : R.conjugate.Space →ₗ[ℂ] S.Space →ₗ[ℂ] ℂ where
  toFun f := (innerₛₗ ℂ (u (R.conjugateEquiv.symm f))).comp v
  map_add' f g := by
    ext1 y
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, map_add, LinearMap.add_apply]
  map_smul' c f := by
    ext1 y
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, map_smulₛₗ,
      starRingEnd_self_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]

set_option maxHeartbeats 9000000 in
private theorem class_contragredient
    (hf : ∀ d x y, ⟪u (R.realization.finiteRepresentation d x),
      v (S.realization.finiteRepresentation d y)⟫_ℂ = ⟪u x, v y⟫_ℂ)
    (hk : ∀ k x y, ⟪u (R.realization.compactRepresentation k x),
      v (S.realization.compactRepresentation k y)⟫_ℂ = ⟪u x, v y⟫_ℂ)
    (hl : ∀ X x y, ⟪u (R.realization.lieAction X x), v y⟫_ℂ +
      ⟪u x, v (S.realization.lieAction X y)⟫_ℂ = 0)
    {x : R.Space} {y : S.Space} (hne : ⟪u x, v y⟫_ℂ ≠ 0) :
    S.realization.IsContragredientOf R.conjugate.realization := by
  have he (a b) : mixedClassPairing R S u v (R.conjugateEquiv a) b = ⟪u a, v b⟫_ℂ := by
    change ⟪u (R.conjugateEquiv.symm (R.conjugateEquiv a)), v b⟫_ℂ = _
    rw [LinearEquiv.symm_apply_apply]
  apply CuspidalOperatorRealization.isContragredientOf_of_nonzero_invariant
    (S := R.conjugate) (T := S) (B := mixedClassPairing R S u v)
  · refine ⟨?_, ?_, ?_⟩
    · intro d f g
      obtain ⟨a, rfl⟩ := R.conjugateEquiv.surjective f
      rw [R.conjugateEquiv_finite d a, he _ _, he a g, hf d a g]
    · intro k f g
      obtain ⟨a, rfl⟩ := R.conjugateEquiv.surjective f
      rw [R.conjugateEquiv_compact k a, he _ _, he a g, hk k a g]
    · intro X f g
      obtain ⟨a, rfl⟩ := R.conjugateEquiv.surjective f
      rw [R.conjugateEquiv_lieAction X a, he _ g, he a _, hl X a g]
  · intro h
    exact hne ((he x y).symm.trans (by rw [h]; rfl))
end Pairing

section Classes
variable (hi : Function.Injective (characterRestrict (canonicalComponent F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
    [(characterRestrict (canonicalComponent F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).range.FiniteIndex]
    (I : Type) [Fintype I] (e : (canonicalTorus F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))).toGrp ≅
        splitTorus (Spec (CommRingCat.of F)) I)
    [hHaar : (Measure.haar : Measure (normOneSubgroup F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))).IsMulRightInvariant]
local notation "hC" => And.right (And.left (isSplitComponent_canonicalComponent F G))
local notation "C" => fullAEL2CuspidalSubmodule F G parabolicDynamic hG T₀ i₀ hi I e hC
local notation "πc" => fullAEL2CuspidalBoundedRightAction F G parabolicDynamic hG T₀ i₀ hi I e hC
local notation "J" => fun (A : CuspidalOperatorRealization F r) (h : IsTrivialOnSplitCentre A) =>
  classMap F r T₀ i₀ A (hasPositiveDescent_of_isTrivialOnSplitCentre F r A h) hi I e hC parabolicDynamic

private theorem classMap_contragredient (hR : IsTrivialOnSplitCentre R) (hS : IsTrivialOnSplitCentre S)
    {x : R.Space} {y : S.Space} (hne : ⟪(J) R hR x, (J) S hS y⟫_ℂ ≠ 0) :
    S.realization.IsContragredientOf R.conjugate.realization := by
  have hact (a : AdelicGroupPoints F G) (u v : ↥C) : ⟪πc a u, πc a v⟫_ℂ = ⟪u,v⟫_ℂ :=
    (fullAEL2CuspidalRightTranslate F G parabolicDynamic hG T₀ i₀ hi I e hC a).toLinearIsometry.inner_map_map u v
  refine class_contragredient R S ((J) R hR) ((J) S hS) ?_ ?_ ?_ hne
  · intro d f g
    rw [classMap_finite, classMap_finite, hact]
  · intro k f g
    rw [classMap_compact, classMap_compact, hact]
  · intro X f g
    have hd (A : CuspidalOperatorRealization F r) (h : IsTrivialOnSplitCentre A) (v : A.Space) :=
      generalLinearCuspidalFormClassDerivative F r parabolicDynamic T₀ i₀ hi I e hC A X v
        ((J) A h v) ((J) A h (A.realization.lieAction X v))
        (isGeneralLinearFormClass_classMap _ _ _ _ _ _ _ _ _ _ _ _)
        (isGeneralLinearFormClass_classMap _ _ _ _ _ _ _ _ _ _ _ _)
    have h := HasDerivAt.inner ℂ (hd R hR f) (hd S hS g)
    simp only [ArchimedeanGL.realLieExponentialCurve_zero, map_one, one_apply_eq_self, hact] at h
    rw [add_comm]
    exact h.unique (hasDerivAt_const _ _)

omit hHaar in
private theorem classMap_inner (hR : IsTrivialOnSplitCentre R) (hS : IsTrivialOnSplitCentre S)
    (x : R.Space) (y : S.Space) :
    ⟪(J) R hR x, (J) S hS y⟫_ℂ =
      normOneRationalPairing F r (R.realization.toContinuous x) (S.realization.toContinuous y) := by
  let L : ↥C →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G) :=
    (canonicalL2Equiv F G).toLinearIsometry.comp (C).subtypeₗᵢ
  have hc (A : CuspidalOperatorRealization F r) (h : IsTrivialOnSplitCentre A) (z : A.Space) :
      IsCanonicalGeneralLinearFormClass F r (L ((J) A h z)) (A.realization.toContinuous z) := by
    change IsGeneralLinearFormClass F r T₀ i₀
      ((canonicalL2Equiv F G).symm ((canonicalL2Equiv F G) ((J) A h z : Lp ℂ 2 _))) _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact isGeneralLinearFormClass_classMap _ _ _ _ _ _ _ _ _ _ _ _
  exact (L.inner_map_map _ _).symm.trans (inner_eq_normOneRationalPairing (hc R hR x) (hc S hS y))

end Classes

/-- Forms in different cuspidal classes with trivial split-centre action are orthogonal
on the norm-one quotient. -/
theorem normOneRationalPairing_eq_zero (hR : IsTrivialOnSplitCentre R) (hS : IsTrivialOnSplitCentre S)
    (hne : R.isoClass ≠ S.isoClass) (x : R.Space) (y : S.Space) :
    normOneRationalPairing F r (R.realization.toContinuous x) (S.realization.toContinuous y) = 0 := by
  let hs := isSplitComponent_canonicalComponent F G
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let := canonical_finiteIndex F G hG
  let := normOneHaarRightInvariant F G (hG).smooth (hG).connectedSpace
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  rw [← classMap_inner R S hi I e hR hS]
  by_contra h
  let u := classMap F r T₀ i₀ R (hasPositiveDescent_of_isTrivialOnSplitCentre F r R hR)
    hi I e hs.1.2 parabolicDynamic
  have hx : ⟪u x, u x⟫_ℂ ≠ 0 := by
    intro hh
    have hx0 : u x = 0 := inner_self_eq_zero.mp hh
    exact h (by rw [show classMap _ _ _ _ _ _ _ _ _ _ _ x = 0 from hx0, inner_zero_left])
  have h₁ := classMap_contragredient R R hi I e hR hR hx
  have h₂ := classMap_contragredient R S hi I e hR hS h
  exact hne ((R.isoClass_eq_iff S).mpr (h₁.nonempty_equivalence h₂))

end Langlands.Global.GeneralLinearResidual
