import Langlands.Global.AdelicLeviCenterCongruenceStatement
import Langlands.Global.InfiniteAdelicLeviCenterComponent
import Langlands.Global.InfiniteAdelicSplitCartanStatement
import Langlands.Global.InfiniteAdelicPointTangentRange
import Langlands.Global.InfiniteAdelicCurveTangentConjugation
import Langlands.Global.InfiniteAdelicRadicalTangentTrace
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.Global.AdelicParabolicModulus
import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Commutative.MultiplicativePartExistence

/-! # The normalized Harish-Chandra congruence from its algebraic components

`LeviRestrictionCenterCongruenceStatement` follows from the independence of the parabolic for
the normalized Levi component (`ParabolicIndependenceStatement`) and the existence of split
Cartan subalgebras and parabolic elements at infinity (`InfiniteAdelicSplitCartanStatement`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  InfiniteAdelicGroupPoints Langlands.Algebra.HarishChandra Langlands.Algebra.ComplexLieExtension

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 4000000 in
/-- The normalized center congruence for Weyl-conjugate parabolics follows from parabolic
independence and the existence of a split Cartan subalgebra and parabolic elements at infinity. -/
theorem leviRestrictionCenterCongruence_of_components
    (hd : ParabolicIndependenceStatement.{u, u})
    (hD : InfiniteAdelicSplitCartanStatement.{u}) :
    LeviRestrictionCenterCongruenceStatement.{u} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ _ p iU l q iV l' w c hG hp hU hl hq hV hl' hw d d'
    hsmooth hsmooth' z Ainf δQ δP SV SU
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M' hsmooth'
  let := smoothLieGroup F M' hsmooth'
  let : LieGroup 𝓘(ℝ, smoothModel F d') (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F M') := LieGroup.of_le (n := ∞) (by simp)
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro hQ hP
  -- The second parabolic `Q₂ = (P, p ≫ int(w))`, with Levi subgroup `c ≫ l` and the same
  -- composite `ι_Q = l' ≫ q`.
  have : IsIso c := hw.isIso
  have hq₂ : IsParabolicSubgroup (p ≫ (G.innerIso w).hom) := hp.comp_iso (G.innerIso w)
  have hl₂ : IsRationalLeviSubgroup (c ≫ l) := hl.iso_comp (asIso c)
  have hcomp : (c ≫ l) ≫ p ≫ (G.innerIso w).hom = l' ≫ q := by
    rw [Category.assoc, ← Category.assoc l p, ← Category.assoc c, hw.comp_eq, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- The two one-parabolic congruences.
  obtain ⟨yQ, hyQ⟩ :=
    (leviCenterComponent F G Q M' V q iV l' hG hq hV hl' hsmooth hsmooth').1 z
  obtain ⟨y₂, hy₂⟩ := (leviCenterComponent F G P M' U (p ≫ (G.innerIso w).hom) iU (c ≫ l)
    hG hq₂ hU hl₂ hsmooth hsmooth').1 z
  rw [hcomp] at hy₂
  -- A maximal torus of `M'` and the split Cartan subalgebra.
  have hM' := hl'.isConnectedReductive
  have : Smooth M'.X.hom := hM'.smooth
  have : IsAffineHom M'.X.hom := hM'.isAffineHom
  obtain ⟨T, t, ht⟩ := exists_isMaximalTorus (G := M')
  obtain ⟨H, hH, hsplit, X₁, hX₁H, hX₁int, hX₁ker, hX₁pos⟩ :=
    hD F G Q M' V q iV l' T t hG hq hV hl' ht hsmooth
  obtain ⟨H₂, hH₂, -, X₂, hX₂H, hX₂int, hX₂ker, hX₂pos⟩ :=
    hD F G P M' U (p ≫ (G.innerIso w).hom) iU (c ≫ l) T t hG hq₂ hU hl₂ ht hsmooth
  have hHH : H₂ = H := by
    apply LieSubalgebra.toSubmodule_injective
    rw [hH₂, hH, hcomp]
  have hX₂H' : X₂ ∈ H := hHH ▸ hX₂H
  rw [hcomp] at hX₂ker
  -- The complexified tangent map of `ι_Q = l' ≫ q`.
  have hcl : IsClosedImmersion (l' ≫ q).hom.hom.left :=
    (hl'.isClosedSubgroup.comp hq.isClosedSubgroup : IsClosedSubgroup (l' ≫ q))
  have : Mono (l' ≫ q).hom.hom := Over.mono_of_mono_left _
  have hιinj := extendLieHom_pointTangent_injective F hsmooth' hsmooth (l' ≫ q)
  have hιrange := range_extendLieHom_pointTangent F hsmooth' hsmooth (l' ≫ q)
  -- Weights of `H` take integer values on `X₁`, `X₂` and vanish together.
  have hweights : ∀ χ : H → ℂ, LieModule.weightSpace
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) χ ≠ ⊥ →
      (∃ n : ℤ, χ ⟨X₁, hX₁H⟩ = n) ∧ (∃ n : ℤ, χ ⟨X₂, hX₂H'⟩ = n) ∧
        (χ ⟨X₁, hX₁H⟩ = 0 ↔ χ ⟨X₂, hX₂H'⟩ = 0) := by
    intro χ hχ
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ LieModule.weightSpace
        (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) χ,
        x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hχ ((LieSubmodule.eq_bot_iff _).mpr hcon)
    have hev : ∀ (Y) (hY : Y ∈ H), LieAlgebra.ad ℂ _ Y x = χ ⟨Y, hY⟩ • x := fun Y hY =>
      (LieModule.mem_weightSpace χ x).mp hx ⟨Y, hY⟩
    have hne : ∀ (Y) (hY : Y ∈ H), (LieAlgebra.ad ℂ _ Y).eigenspace (χ ⟨Y, hY⟩) ≠ ⊥ := by
      intro Y hY h
      have hmem : x ∈ (LieAlgebra.ad ℂ _ Y).eigenspace (χ ⟨Y, hY⟩) :=
        Module.End.mem_eigenspace_iff.mpr (hev Y hY)
      rw [h, Submodule.mem_bot] at hmem
      exact hx0 hmem
    have hker : ∀ (Y) (hY : Y ∈ H), χ ⟨Y, hY⟩ = 0 ↔ x ∈ LinearMap.ker (LieAlgebra.ad ℂ _ Y) := by
      intro Y hY
      rw [LinearMap.mem_ker, hev Y hY, smul_eq_zero, or_iff_left hx0]
    refine ⟨hX₁int _ (hne X₁ hX₁H), hX₂int _ (hne X₂ hX₂H'), ?_⟩
    rw [hker X₁ hX₁H, hker X₂ hX₂H', hX₁ker, hX₂ker]
  -- Structure of the radicals `V` and `U` and of the Levi subgroups.
  have hVc := hV.1.isClosedSubgroup
  have hUc := hU.1.isClosedSubgroup
  have : IsAffine V.X.left := AdelicGroupPoints.isAffine_left_of_isClosedSubgroup F iV hVc
  have : IsAffine U.X.left := AdelicGroupPoints.isAffine_left_of_isClosedSubgroup F iU hUc
  have : LocallyOfFiniteType V.X.hom := CommutativeDecomposition.locallyOfFiniteType_of_isClosedSubgroup iV hVc
  have : LocallyOfFiniteType U.X.hom := CommutativeDecomposition.locallyOfFiniteType_of_isClosedSubgroup iU hUc
  have : LocallyOfFiniteType M'.X.hom :=
    CommutativeDecomposition.locallyOfFiniteType_of_isClosedSubgroup l' hl'.isClosedSubgroup
  have : IsAffine M.X.left := AdelicGroupPoints.isAffine_left_of_isClosedSubgroup F l hl.isClosedSubgroup
  have : LocallyOfFiniteType M.X.hom := CommutativeDecomposition.locallyOfFiniteType_of_isClosedSubgroup l hl.isClosedSubgroup
  have : IsClosedImmersion iV.hom.hom.left := hVc
  have : IsClosedImmersion iU.hom.hom.left := hUc
  have : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
  have : IsClosedImmersion (p ≫ (G.innerIso w).hom).hom.hom.left := hq₂.isClosedSubgroup
  have : Mono iV.hom.hom := Over.mono_of_mono_left _
  have : Mono iU.hom.hom := Over.mono_of_mono_left _
  have : Mono q.hom.hom := Over.mono_of_mono_left _
  have : Mono (p ≫ (G.innerIso w).hom).hom.hom := Over.mono_of_mono_left _
  have hVq : IsClosedImmersion (iV ≫ q).hom.hom.left :=
    (hVc.comp hq.isClosedSubgroup : IsClosedSubgroup (iV ≫ q))
  have hUp : IsClosedImmersion (iU ≫ p ≫ (G.innerIso w).hom).hom.hom.left :=
    (hUc.comp hq₂.isClosedSubgroup : IsClosedSubgroup (iU ≫ p ≫ (G.innerIso w).hom))
  obtain ⟨eV, hsmoothV⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    V.X.hom hV.1.smooth hV.1.connectedSpace
  obtain ⟨eU, hsmoothU⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    U.X.hom hU.1.smooth hU.1.connectedSpace
  have : FiniteDimensional ℝ
      (GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)) :=
    (tangentSpaceCastModel 𝓘(ℝ, smoothModel F d)
      (1 : InfiniteAdelicGroupPoints F G)).toLinearEquiv.symm.finiteDimensional
  -- The real radical directions and the derivatives of the normalizing factors.
  set S₂ : Set (InfiniteAdelicGroupPoints F G) :=
    Set.range (U.affinePointsTarget (iU ≫ p ≫ (G.innerIso w).hom)
      (CommAlgCat.of F (InfiniteAdeleRing F)))
  let VRQ := Submodule.span ℝ (curveTangents F hsmooth SV)
  let VR₂ := Submodule.span ℝ (curveTangents F hsmooth S₂)
  have hVRQ := mem_span_curveTangents_iff F hsmooth hsmoothV (iV ≫ q)
  have hVR₂ := mem_span_curveTangents_iff F hsmooth hsmoothU (iU ≫ p ≫ (G.innerIso w).hom)
  -- The derivative of each inverse square root of the modulus is minus a half trace.
  set φ := pointTangentLieHom F hsmooth' hsmooth (l' ≫ q)
  have e₂ : c ≫ l ≫ p ≫ (G.innerIso w).hom = l' ≫ q := by
    rw [← hcomp]
    simp only [Category.assoc]
  have hφQ : ∀ Y, Set.MapsTo (LieAlgebra.ad ℝ _ (φ Y)) VRQ VRQ := fun Y => by
    have h := pointTangent_lie_mem F hsmooth hsmooth' (l := l') hV.1.isNormal (𝟙 M') VRQ hVRQ Y
    simp only [Category.id_comp] at h
    exact h
  have hφ₂ : ∀ Y, Set.MapsTo (LieAlgebra.ad ℝ _ (φ Y)) VR₂ VR₂ := fun Y => by
    have h := pointTangent_lie_mem F hsmooth hsmooth' (l := l) (q := p ≫ (G.innerIso w).hom)
      hU.1.isNormal c VR₂ hVR₂ Y
    rw [e₂] at h
    exact h
  have hlamQ : ∀ Y, 2 * (-(identityDerivative F hsmooth' δQ)) Y =
      ((LinearMap.trace ℝ VRQ ((LieAlgebra.ad ℝ _ (φ Y)).restrict (hφQ Y)) : ℝ) : ℂ) := by
    intro Y
    have h := identityDerivative_halfModulus_eq_radicalTrace F hsmooth hsmooth' hG hq hV hl'
      (𝟙 M') VRQ hVRQ Y
    have hfun : (fun m => parameterPower F Q (-halfModulusParameter F Q)
        (AdelicGroupPoints.map F M' Q (𝟙 M' ≫ l') (ofInfinite F M' m))) = δQ := by
      simp only [Category.id_comp]
      rfl
    rw [hfun, trace_restrict_eq_of_eq (show LieAlgebra.ad ℝ _
        (pointTangent F hsmooth' hsmooth (𝟙 M' ≫ l' ≫ q) Y) = LieAlgebra.ad ℝ _ (φ Y) by
          rw [Category.id_comp]; rfl) _ (hφQ Y)] at h
    rw [LinearMap.neg_apply, h]
    ring
  have hlam₂' : ∀ Y, 2 * (-(identityDerivative F hsmooth' δP)) Y =
      ((LinearMap.trace ℝ VR₂ ((LieAlgebra.ad ℝ _ (φ Y)).restrict (hφ₂ Y)) : ℝ) : ℂ) := by
    intro Y
    have h : identityDerivative F hsmooth' δP Y = _ :=
      identityDerivative_halfModulus_eq_radicalTrace F hsmooth hsmooth' hG hq₂ hU hl c VR₂ hVR₂ Y
    rw [trace_restrict_eq_of_eq (show LieAlgebra.ad ℝ _
        (pointTangent F hsmooth' hsmooth (c ≫ l ≫ p ≫ (G.innerIso w).hom) Y) =
          LieAlgebra.ad ℝ _ (φ Y) by rw [e₂]; rfl) _ (hφ₂ Y)] at h
    rw [LinearMap.neg_apply, h]
    ring
  -- The complexified forms `λ₁`, `λ₂`.
  let lam₁ := linear (-(identityDerivative F hsmooth' δQ))
  let lam₂ := linear (-(identityDerivative F hsmooth' δP))
  have hlam₁ : ∀ Y Y', lam₁ ⁅Y, Y'⁆ = 0 :=
    linear_lie_eq_zero _ (fun X Y => by rw [LinearMap.neg_apply, hQ X Y, neg_zero])
  have hlam₂ : ∀ Y Y', lam₂ ⁅Y, Y'⁆ = 0 :=
    linear_lie_eq_zero _ (fun X Y => by rw [LinearMap.neg_apply, hP X Y, neg_zero])
  have hWQ : positiveEigenSubmodule X₁ = VRQ.baseChange ℂ := by
    rw [hX₁pos]
    show _ = (Submodule.span ℝ (curveTangents F hsmooth SV)).baseChange ℂ
    rw [Submodule.baseChange_span]
    rfl
  have hW₂ : positiveEigenSubmodule X₂ = VR₂.baseChange ℂ := by
    rw [hX₂pos]
    show _ = (Submodule.span ℝ (curveTangents F hsmooth S₂)).baseChange ℂ
    rw [Submodule.baseChange_span]
    rfl
  have htr₁ := two_mul_linear_eq_trace φ VRQ hφQ _ hlamQ (positiveEigenSubmodule X₁) hWQ
  have htr₂ := two_mul_linear_eq_trace φ VR₂ hφ₂ _ hlam₂' (positiveEigenSubmodule X₂) hW₂
  -- Independence of the normalized Levi component.
  have hkey := hd (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G))
    H hsplit (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, smoothModel F d') (InfiniteAdelicGroupPoints F M'))
    (extendLieHom φ) ⟨X₁, hX₁H⟩ ⟨X₂, hX₂H'⟩ hweights hιinj (hιrange.trans hX₁ker.symm)
    lam₁ lam₂ hlam₁ hlam₂ htr₁ htr₂ z yQ y₂
    (by
      have h := hyQ
      rw [curveRightIdeal_eq_generatorRightIdeal] at h
      rw [hX₁pos]
      exact h)
    (by
      have h := hy₂
      rw [curveRightIdeal_eq_generatorRightIdeal] at h
      rw [hX₂pos]
      exact h)
  -- The common element `y`.
  refine ⟨scalarShift lam₁ hlam₁ yQ, ?_, ?_⟩
  · have hshift : envelopingCharacterShift F hsmooth' δQ hQ (scalarShift lam₁ hlam₁ yQ) = yQ := by
      change scalarShift (linear (identityDerivative F hsmooth' δQ))
        (linear_lie_eq_zero _ hQ) (scalarShift lam₁ hlam₁ yQ) = yQ
      apply scalarShift_scalarShift_eq_self
      show linear _ + linear (-(identityDerivative F hsmooth' δQ)) = 0
      rw [linear_neg, add_neg_cancel]
    rw [hshift]
    exact hyQ
  · have hshift : envelopingCharacterShift F hsmooth' δP hP (scalarShift lam₁ hlam₁ yQ) = y₂ := by
      rw [hkey]
      change scalarShift (linear (identityDerivative F hsmooth' δP))
        (linear_lie_eq_zero _ hP) (scalarShift lam₂ hlam₂ y₂) = y₂
      apply scalarShift_scalarShift_eq_self
      show linear _ + linear (-(identityDerivative F hsmooth' δP)) = 0
      rw [linear_neg, add_neg_cancel]
    rw [hshift]
    -- Transport the congruence for `Q₂` back to `P` by the adjoint action of `w⁻¹`.
    have h1 := adelicEnvelopingConjugation_mem_curveRightIdeal F hsmooth (infinitePoint F w)⁻¹ S₂ hy₂
    rw [map_sub, adelicEnvelopingCenterConjugation F G hsmooth hG _
      (z : AdelicEnvelopingAlgebra F G hsmooth) z.2,
      adelicEnvelopingConjugation_pointEnvelopingMap] at h1
    have e₃ : (l' ≫ q) ≫ (G.innerIso w).inv = c ≫ l ≫ p := by
      rw [hw.comp_eq, Category.assoc]
    rw [e₃] at h1
    refine curveRightIdeal_mono F hsmooth ?_ h1
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨u, ?_⟩
    rw [show iU ≫ p ≫ (G.innerIso w).hom = (iU ≫ p) ≫ (G.innerIso w).hom from
      (Category.assoc _ _ _).symm, affinePointsTarget_comp F (iU ≫ p) (G.innerIso w).hom u,
      InfiniteAdelicGroupPoints.affinePointsTarget_innerIso_hom]
    group
    rfl

end Langlands.Global
