import Langlands.Automorphic.GroupSchemeCanonicalCuspidalAlgebraicDecompositionStatement
import Langlands.Automorphic.GroupSchemeCanonicalFixedProfileCuspidalFinitenessProof
import Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityProof
import Langlands.Global.AdelicFiniteProjectionReduction
import Langlands.Global.AdelicParabolicConstantTermAutomorphy
import Langlands.Global.AdelicSquareIntegrableProjectionAutomorphyProof
import Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteSubmoduleProof

/-! # The algebraic direct sum of the canonical classical cuspidal image -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints InfiniteAdelicGroupPoints

private theorem isInternal_comap_of_finite_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Index : Type u} [DecidableEq Index] (C : Submodule ℂ H)
    (P : Index → Submodule ℂ H) [∀ i, CompleteSpace (P i)]
    (hOrtho : OrthogonalFamily ℂ (fun i => ↥(P i)) (fun i => (P i).subtypeₗᵢ))
    (hProjection : ∀ v ∈ C, (∀ i, (P i).starProjection v ∈ C) ∧
      ∃ s : Finset Index, ∑ i ∈ s, (P i).starProjection v = v) :
    DirectSum.IsInternal (fun i => (P i).comap C.subtype) := by
  let A (i : Index) : Submodule ℂ C := (P i).comap C.subtype
  have hFamily : OrthogonalFamily ℂ (fun i => ↥(A i)) (fun i => (A i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    exact Submodule.IsOrtho.comap (𝕜 := ℂ) C.subtypeₗᵢ (hOrtho.isOrtho hij)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A := A) hFamily.independent ?_
  apply top_unique
  intro v _
  obtain ⟨hMem, s, hs⟩ := hProjection v.val v.property
  let component (i : Index) : C := ⟨(P i).starProjection v.val, hMem i⟩
  have hComponent (i : Index) : component i ∈ A i := (P i).starProjection_apply_mem v.val
  have hvs : ∑ i ∈ s, component i = v := by
    apply C.subtype_injective
    rw [map_sum]
    exact hs
  rw [← hvs]
  exact Submodule.sum_mem _ fun i _ => le_iSup A i (hComponent i)

/-- Project each classical cuspidal vector inside its finite-dimensional profile space. -/
theorem groupSchemeCanonicalCuspidalAlgebraicDecomposition :
    GroupSchemeCanonicalCuspidalAlgebraicDecompositionStatement.{u} := by
  classical
  intro F _ _ G _ _ _ hPD hG K hK N d rho hN hrho hsmooth hcalc
    S C π Index _ P _ hSum hInvariant
  let : CompleteSpace S :=
    (isClosed_canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG).completeSpace_coe
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  let hKinf := hK.isMaximalCompact_comap_ofInfinite
  have hRep (x : S) := mem_canonicalCuspidalFormL2Image_iff_representative
    F G hPD hG Kinf rho hN hrho hKinf hsmooth hcalc x.val x.property
  have hDecompose (v : S) (hv : v ∈ C) :
      (∀ i, (P i).starProjection v ∈ C) ∧
        ∃ s : Finset Index, ∑ i ∈ s, (P i).starProjection v = v := by
    obtain ⟨φ, hφ, hcent, hvEq⟩ := (hRep v).mp hv
    obtain ⟨L, hLo, hφL⟩ := hφ.2.1.2.2
    obtain ⟨J, hJ, hφJ⟩ := hφ.2.2.2.1
    let E := Submodule.span ℂ (Set.range fun g : AdelicGroupPoints F G =>
      fun k : Kinf => φ (g * ofInfinite F G k))
    have hE : FiniteDimensional ℂ E := finiteDimensional_span_infiniteSlices hφ.2.2.1
    have hφE (g : AdelicGroupPoints F G) : (fun k : Kinf => φ (g * ofInfinite F G k)) ∈ E :=
      Submodule.subset_span ⟨g, rfl⟩
    obtain ⟨W, hW, hWmem⟩ := groupSchemeCanonicalFixedProfileCuspidalFiniteness
      F G hPD hG K hK rho hN hrho hsmooth hcalc J hJ L hLo E hE
    have hWS : W ≤ S := fun x hx => ((hWmem x).mp hx).1
    let U := W.comap S.subtype
    let : FiniteDimensional ℂ U := (Submodule.comapSubtypeEquivOfLe hWS).symm.finiteDimensional
    have hvU : v ∈ U := (hWmem v.val).mpr
      ⟨v.property, φ, hφ, hcent, hφL, hφJ, hφE, hvEq⟩
    have hUC : U ≤ C := by
      intro w hw
      obtain ⟨_, ψ, hψ, hψcent, _, _, _, hwEq⟩ := (hWmem w.val).mp hw
      exact (hRep w).mpr ⟨ψ, hψ, hψcent, hwEq⟩
    have hStable (i : Index) (w : S) (hw : w ∈ U) : (P i).starProjection w ∈ U := by
      obtain ⟨_, ψ, hψ, hψcent, hψL, hψJ, hψE, hwEq⟩ := (hWmem w.val).mp hw
      let Q := (P i).map S.subtypeₗᵢ.toLinearMap
      let : CompleteSpace Q := S.subtypeₗᵢ.completeSpace_map (P i)
      have hQInv (g : AdelicGroupPoints F G) (x : Lp ℂ 2 (canonicalMeasure F G))
          (hx : x ∈ Q) : canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ Q := by
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
        exact Submodule.mem_map.mpr ⟨π g a, hInvariant i g a ha, rfl⟩
      obtain ⟨projected, hProjected, hProjectedCentre, hProjectedLevel,
        hProjectedIdeal, hProjectedProfiles, hprojEq⟩ := squareIntegrableProjectionAutomorphy F G hG K rho
        hsmooth hcalc hK hrho J hJ L hLo E hE ψ hψ.1 hψcent hψ.2.1 hψL hψJ hψE
        w.val hwEq Q hQInv
      have hMap : ((P i).starProjection w).val = Q.starProjection w.val :=
        S.subtypeₗᵢ.map_starProjection (P i) w
      exact (hWmem ((P i).starProjection w).val).mpr
        ⟨((P i).starProjection w).property, projected, hProjected, hProjectedCentre,
          hProjectedLevel, hProjectedIdeal, hProjectedProfiles, by rw [hMap]; exact hprojEq⟩
    obtain ⟨s, _, _, hSumU, _⟩ :=
      Langlands.Analysis.orthogonalHilbertSumFiniteSubmodule Index S P hSum U hStable
    exact ⟨fun i => hUC (hStable i v hvU), s, hSumU v hvU⟩
  exact ⟨fun i v hv => (hDecompose v hv).1 i, fun v hv => (hDecompose v hv).2,
    isInternal_comap_of_finite_projection C P hSum.OrthogonalFamily hDecompose⟩

end Langlands.Global.RestrictionSplitCentre
