import Langlands.Global.AdelicL2FiniteVectorDensity
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Automorphic.GroupSchemeCanonicalCuspidalIsotypicDecompositionStatement
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalCompactnessProof
import Langlands.Representation.Unitary.InvariantSubspaceDiscreteDecompositionProof

/-! # Discrete decomposition of the cuspidal subspace of the canonical quotient

The cuspidal subspace of `L²([G])` is the closure of an orthogonal sum of irreducible closed
invariant subspaces, each equivalent to finitely many others, together with two Hilbert-space
lemmas used with such a decomposition. See the paired Markdown.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold InnerProductSpace CompactlySupported

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  Langlands.Analysis Langlands.FiniteVectors AdelicGroupPoints InfiniteAdelicGroupPoints
  RestrictionSplitCentre PositiveRealTorus

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If a bijection `f : A → B` between two subspaces satisfies the intertwining relation for
`L` and `A` is stable under `L`, then its inverse satisfies the same relation. -/
theorem intertwining_inverse (A B : Submodule ℂ E) (f : A → B) (g : B → A)
    (hgf : ∀ y, f (g y) = y) (hfg : ∀ x, g (f x) = x) (L : E → E)
    (hA : ∀ x ∈ A, L x ∈ A)
    (hf : ∀ x x' : A, (x' : E) = L x → (f x' : E) = L (f x)) :
    ∀ y y' : B, (y' : E) = L y → (g y' : E) = L (g y) := by
  intro y y' h
  let x' : A := ⟨L (g y), hA _ (g y).2⟩
  have h1 := hf (g y) x' rfl
  rw [hgf] at h1
  have h2 : f x' = y' := Subtype.ext (h1.trans h.symm)
  rw [← h2, hfg]

/-- Let `A` be a pairwise orthogonal family of complete subspaces whose sum is dense in `S`, and
let `B` be a finite subfamily. A vector of `S` whose projections to the members of `A` outside
`B` vanish is the sum of its projections to the members of `B`. -/
theorem eq_sum_starProjection_of_dense (S : Submodule ℂ E) (A : Set (Submodule ℂ E))
    [∀ P : A, CompleteSpace P.val] (hpair : A.Pairwise (fun P Q => P ⟂ Q))
    (hspan : (sSup A).topologicalClosure = S) (B : Finset A) (y : E) (hy : y ∈ S)
    (hzero : ∀ P : A, P ∉ B → P.val.starProjection y = 0) :
    y = ∑ P ∈ B, P.val.starProjection y := by
  classical
  have hAS (P : A) : P.val ≤ S := by
    rw [← hspan]
    exact (le_sSup P.2).trans (sSup A).le_topologicalClosure
  set z := y - ∑ P ∈ B, P.val.starProjection y with hz
  have hzS : z ∈ S :=
    S.sub_mem hy (S.sum_mem fun P _ => hAS P (P.val.starProjection_apply_mem y))
  have hortho (P Q : A) (hPQ : P ≠ Q) (u v : E) (hu : u ∈ P.val) (hv : v ∈ Q.val) :
      ⟪u, v⟫_ℂ = 0 :=
    (hpair P.2 Q.2 (fun h => hPQ (Subtype.ext h))).inner_eq hu hv
  have hself (P : A) (w : E) (hw : w ∈ P.val) : ⟪P.val.starProjection y, w⟫_ℂ = ⟪y, w⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, (P.val.starProjection_eq_self_iff).mpr hw]
  have hperp (P : A) (w : E) (hw : w ∈ P.val) : ⟪z, w⟫_ℂ = 0 := by
    rw [hz, inner_sub_left, sum_inner]
    by_cases hP : P ∈ B
    · rw [Finset.sum_eq_single P (fun Q _ hQP =>
        hortho Q P hQP _ _ (Q.val.starProjection_apply_mem y) hw)
        (fun h => absurd hP h), hself P w hw, sub_self]
    · rw [Finset.sum_eq_zero (fun Q hQ =>
        hortho Q P (fun h => hP (h ▸ hQ)) _ _ (Q.val.starProjection_apply_mem y) hw),
        sub_zero, ← hself P w hw, hzero P hP, inner_zero_left]
  have hker : S ≤ (innerSL ℂ z).ker := by
    rw [← hspan]
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun P hP w hw => ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rw [LinearMap.mem_ker]
    exact hperp ⟨P, hP⟩ w hw
  have hzz : ⟪z, z⟫_ℂ = 0 := by
    have h := hker hzS
    rw [LinearMap.mem_ker] at h
    exact h
  have hz0 : z = 0 := inner_self_eq_zero.mp hzz
  rw [hz] at hz0
  exact sub_eq_zero.mp hz0

end Hilbert

/-- **Discrete decomposition of the cuspidal subspace.** The cuspidal subspace `S` of
`L²([G])` is the closure of the sum of a pairwise orthogonal family of nonzero irreducible
closed invariant subspaces, and each of them is unitarily equivalent to only finitely many
members of the family. This is the abstract decomposition theorem for a closed invariant
subspace on which the integrated operators of compactly supported functions are compact; the
compactness is transported from the positive-torus model of the cuspidal subspace. -/
theorem canonicalFullAEL2CuspidalDiscreteDecomposition (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hPD : ParabolicDynamicStatement.{0})
    (hG : IsConnectedReductive G) :
    ∃ A : Set (Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))),
      (∀ P ∈ A, P ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG ∧
        P ≠ ⊥ ∧ IsClosed (P : Set (Lp ℂ 2 (canonicalMeasure F G))) ∧
        (∀ (g : AdelicGroupPoints F G), ∀ x ∈ P, canonicalL2BoundedRightAction hG g x ∈ P) ∧
        ∀ Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)), Q ≤ P →
          IsClosed (Q : Set (Lp ℂ 2 (canonicalMeasure F G))) →
          (∀ (g : AdelicGroupPoints F G), ∀ x ∈ Q, canonicalL2BoundedRightAction hG g x ∈ Q) →
          Q = ⊥ ∨ Q = P) ∧
      A.Pairwise (fun P Q => P ⟂ Q) ∧
      (sSup A).topologicalClosure =
        canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG ∧
      ∀ P ∈ A, ∀ hPi : (∀ (g : AdelicGroupPoints F G), ∀ x ∈ P,
          canonicalL2BoundedRightAction hG g x ∈ P),
        {Q : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)) | Q ∈ A ∧ ∃ U : P ≃ₗᵢ[ℂ] Q,
          ∀ (g : AdelicGroupPoints F G) (x : P),
            (U ⟨canonicalL2BoundedRightAction hG g x, hPi g x x.2⟩ :
              Lp ℂ 2 (canonicalMeasure F G)) =
              canonicalL2BoundedRightAction hG g (U x)}.Finite := by
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let S := canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  have hSclosed : IsClosed (S : Set E) :=
    isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG
  have hSinv : ∀ (a : AdelicGroupPoints F G), ∀ x ∈ S, R a x ∈ S := fun a x hx =>
    (canonicalFullAEL2CuspidalSubrepresentation F G centralSplitTorusCharacter hPD
      hG).apply_mem_toSubmodule a hx
  have hRn (g : AdelicGroupPoints F G) (x : E) : ‖R g x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG g x
  have hRunit (g : AdelicGroupPoints F G) (x y : E) : ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_canonicalL2RightAction hG g x y
  let dg : Measure (AdelicGroupPoints F G) := Measure.haar
  have hRcont (x : E) : Continuous fun g => R g x := continuous_canonicalL2RightAction_orbit hG x
  have hRmeas (x : E) : AEStronglyMeasurable (fun g => R g x) dg :=
    (hRcont x).stronglyMeasurable.aestronglyMeasurable
  have hcompactE (f : C_c(AdelicGroupPoints F G, ℂ)) (hf : Integrable f dg) :
      IsCompactOperator ((integratedIsometricAction dg R hRn hRmeas f hf).comp S.subtypeL) := by
    let := canonical_finiteIndex F G hG
    let := normOneHaar_isMulRightInvariant_of_connectedReductive F G hG
    let : CompleteSpace S := hSclosed.completeSpace_coe
    let hq := canonicalSubgroup_eq_imageSubgroup F G
    let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
    let hc := (isSplitComponent_canonicalComponent F G).1.2
    let hT := (isSplitComponent_canonicalComponent F G).1.1.1
    let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
    obtain ⟨J, _, ⟨e⟩⟩ := (isSplitComponent_canonicalComponent F G).1.1.1
    let : Fintype J := Fintype.ofFinite J
    let U : fullAEL2CuspidalSubmodule F G hPD hG (canonicalTorus F G)
        (canonicalComponent F G) hi J e hc ≃ₗᵢ[ℂ] S :=
      fullAEL2CuspidalEquiv F G hPD hG hq hi J e hc
    let πS : AdelicGroupPoints F G →* (S →L[ℂ] S) :=
      quotientFullAEL2CuspidalBoundedRightAction F G hPD hG hq hi hc hT hInv
    have hnorm (g : AdelicGroupPoints F G) (x : S) : ‖πS g x‖ = ‖x‖ :=
      norm_quotientFullAEL2CuspidalBoundedRightAction F G hPD hG hq hi hc hT hInv g x
    have hmeas (x : S) : AEStronglyMeasurable (fun g => πS g x) dg :=
      quotientFullAEL2CuspidalOrbit_aestronglyMeasurable F G hPD hG hq hi hc hT hInv dg x
    let B := fullAEL2CuspidalIntegratedAction F G hPD hG (canonicalTorus F G)
      (canonicalComponent F G) hi J e hc dg f hf
    have hBc : IsCompactOperator B :=
      groupSchemeFullAEL2CuspidalCompactness F G hPD hG (canonicalTorus F G)
        (canonicalComponent F G) hi J e hc f hf
    let C : S →L[ℂ] S :=
      quotientFullAEL2CuspidalIntegratedAction F G hPD hG hq hi hc hT hInv dg f hf
    have hCS : integratedIsometricAction dg πS hnorm hmeas f hf =
        U.toLinearIsometry.toContinuousLinearMap.comp
          (B.comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
      apply ContinuousLinearMap.ext
      intro x
      change (∫ g, f g • πS g x ∂dg) = U (B (U.symm x))
      have h : U (B (U.symm x)) = C (U (U.symm x)) :=
        fullAEL2CuspidalEquiv_integratedAction F G hPD hG hq hi J e hc hInv dg f hf (U.symm x)
      calc
        (∫ g, f g • πS g x ∂dg) = C x :=
          (quotientFullAEL2CuspidalIntegratedAction_apply F G hPD hG hq hi hc hT hInv dg f hf
            x).symm
        _ = U (B (U.symm x)) := (h.trans (congrArg C (U.apply_symm_apply x))).symm
    have hcS : IsCompactOperator (integratedIsometricAction dg πS hnorm hmeas f hf) := by
      rw [hCS]
      exact (hBc.comp_clm U.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
        U.toLinearIsometry.toContinuousLinearMap
    have hES : (integratedIsometricAction dg R hRn hRmeas f hf).comp S.subtypeL =
        S.subtypeL.comp (integratedIsometricAction dg πS hnorm hmeas f hf) := by
      apply ContinuousLinearMap.ext
      intro x
      change (∫ g, f g • R g (x : E) ∂dg) = S.subtypeL (∫ g, f g • πS g x ∂dg)
      rw [← ContinuousLinearMap.integral_comp_comm S.subtypeL
        (isometricActionIntegrand_integrable dg πS hnorm hmeas f hf x)]
      rfl
    rw [hES]
    exact hcS.clm_comp S.subtypeL
  exact invariantSubspaceDiscreteDecomposition.{0, 0} dg R (fun g x y => hRunit g x y) hRcont S
    hSclosed hSinv hcompactE

end Langlands.Global
