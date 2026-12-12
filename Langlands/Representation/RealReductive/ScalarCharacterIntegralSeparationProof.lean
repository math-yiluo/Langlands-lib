import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotient
import Langlands.Representation.RealReductive.IrreducibleGKInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.ScalarCharacterIntegralSeparationStatement
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Proof of reduction to scalar infinitesimal characters -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem finiteDimensionalGK_irreducible (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ V.Space] (hIrr : V.IsIrreducible) :
    IsIrreducibleGKModule (harishChandraKAction R V.toFrechet)
      (harishChandraLieAction R V.toFrechet) := by
  let e := R.finiteDimensionalHarishChandraEquiv V
  let : Nontrivial V.Space := hIrr.1
  refine ⟨e.symm.injective.nontrivial, fun U hK hX => ?_⟩
  have hAdm : IsAdmissibleLC V.action R.maximalCompact := fun _ _ _ => inferInstance
  have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
  let T := U.map e.toLinearMap
  have hClosed : IsClosed (T : Set V.Space) := T.closed_of_finiteDimensional
  have hInv := topologicalClosure_map_invariant hAdm hHC U hK hX
  change ∀ g y, y ∈ T.topologicalClosure → V.action g y ∈ T.topologicalClosure at hInv
  rw [hClosed.submodule_topologicalClosure_eq] at hInv
  exact (hIrr.2 T hClosed hInv).imp
    (Submodule.map_eq_bot_iff (e := e)).mp (Submodule.map_eq_top_iff (e := e)).mp

variable [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]

omit [IsTopologicalGroup G] in
private theorem integrable_action_on_top (μ : Measure (⊤ : Subgroup G))
    [IsFiniteMeasureOnCompacts μ] (f : G → ℂ) (hf : Continuous f) (hComp : HasCompactSupport f)
    (V : HilbertRepresentation.{v, w} G) (x : V.Space) :
    Integrable (fun g : (⊤ : Subgroup G) => f g • V.action g x) μ := by
  have hV : Continuous (fun g : (⊤ : Subgroup G) => V.action g x) :=
    V.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hSupp : HasCompactSupport (fun g : (⊤ : Subgroup G) => f g.val) :=
    hComp.comp_isClosedEmbedding
      (IsClosed.isClosedEmbedding_subtypeVal
        (show IsClosed ((⊤ : Subgroup G) : Set G) from isClosed_univ))
  exact ((hf.comp continuous_subtype_val).smul hV).integrable_of_hasCompactSupport hSupp.smul_right

omit [IsTopologicalGroup G] in
private theorem integral_of_subspace (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ]
    (f : G → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (V : HilbertRepresentation.{v, w} G) (S : Submodule ℂ V.Space) [CompleteSpace S]
    (hS : ∀ g x, x ∈ S → V.action g x ∈ S) (x : S) :
    S.subtypeL (∫ g : (⊤ : Subgroup G), f g • (V.invariantSubspace S hS).action g x ∂μ) =
      ∫ g : (⊤ : Subgroup G), f g • V.action g (x : V.Space) ∂μ := by
  rw [← S.subtypeL.integral_comp_comm (integrable_action_on_top μ f hf hc
    (V.invariantSubspace S hS) x)]
  exact integral_congr_ae (ae_of_all _ fun g =>
    map_smul S.subtypeL (f g) ((V.invariantSubspace S hS).action g x))

set_option maxHeartbeats 600000 in
/-- An irreducible finite-dimensional test representation has scalar infinitesimal character.
An invariant subspace and its invariant orthogonal complement reduce the general case. -/
theorem scalarCharacterIntegralSeparation (R : RealReductiveGroup 𝔸 G) :
    ScalarCharacterIntegralSeparationStatement.{u, v, w} R := by
  intro hCenter adj μ hμ f hf hComp hScalar
  let : IsFiniteMeasureOnCompacts μ := hμ
  have hAll (d : ℕ) (V : HilbertRepresentation.{v, w} G) (hFd : FiniteDimensional ℂ V.Space)
      (hd : Module.finrank ℂ V.Space = d)
      (hAdj : ∀ (g : G) (x y : V.Space), ⟪V.action (adj g) x, y⟫_ℂ = ⟪x, V.action g y⟫_ℂ) :
      ∀ x : V.Space, (∫ g : (⊤ : Subgroup G), f g • V.action g x ∂μ) = 0 := by
    induction d using Nat.strong_induction_on generalizing V with
    | h d ih =>
      let : FiniteDimensional ℂ V.Space := hFd
      intro x
      by_cases hIrr : V.IsIrreducible
      · have hAdm : IsAdmissibleLC V.action R.maximalCompact := fun _ _ _ => inferInstance
        have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
        obtain ⟨χ, hχ⟩ := irreducibleGKInfinitesimalCharacter R _ _ hHC.2.2
          (isAdmissibleGKModule_of_isHarishChandraModuleOf hAdm hHC)
          (finiteDimensionalGK_irreducible R V hIrr) hCenter
        exact hScalar V hFd χ hχ x
      by_cases hNontrivial : Nontrivial V.Space
      · have hProper : ∃ S : Submodule ℂ V.Space,
            (∀ g y, y ∈ S → V.action g y ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
          by_contra! h
          exact hIrr ⟨hNontrivial, fun S _ hS => or_iff_not_imp_left.mpr (h S hS)⟩
        obtain ⟨S, hS, hBot, hTop⟩ := hProper
        have hPerp (g : G) (y : V.Space) (hy : y ∈ Sᗮ) : V.action g y ∈ Sᗮ :=
          (S.mem_orthogonal _).mpr fun z hz => (hAdj g z y).symm.trans
            ((S.mem_orthogonal _).mp hy (V.action (adj g) z) (hS (adj g) z hz))
        have hSmaller (W : Submodule ℂ V.Space) (hW : W ≠ ⊤) : Module.finrank ℂ W < d := by
          rw [← hd]
          simpa only [finrank_top] using
            Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
        have hZero (W : Submodule ℂ V.Space) (hW : W ≠ ⊤)
            (hInv : ∀ g y, y ∈ W → V.action g y ∈ W) (y : W) :
            (∫ g : (⊤ : Subgroup G), f g • V.action g (y : V.Space) ∂μ) = 0 := by
          let P := V.invariantSubspace W hInv
          have hp : (∫ g : (⊤ : Subgroup G), f g • P.action g y ∂μ) = 0 := by
            exact ih (Module.finrank ℂ W) (hSmaller W hW) P
              (show FiniteDimensional ℂ W by infer_instance) rfl
              (fun g a b => hAdj g a.val b.val) y
          exact (integral_of_subspace μ f hf hComp V W hInv y).symm.trans
            ((congrArg W.subtypeL hp).trans (map_zero _))
        let y := S.orthogonalProjectionOnto x
        let z := Sᗮ.orthogonalProjectionOnto x
        have hx : (y : V.Space) + (z : V.Space) = x := S.starProjection_add_starProjection_orthogonal x
        have hy := hZero S hTop hS y
        have hz := hZero Sᗮ (fun h => hBot ((S.orthogonal_eq_top_iff).mp h)) hPerp z
        calc
          (∫ g : (⊤ : Subgroup G), f g • V.action g x ∂μ) =
              ∫ g : (⊤ : Subgroup G),
                f g • V.action g (y : V.Space) + f g • V.action g (z : V.Space) ∂μ := by
            exact integral_congr_ae (ae_of_all _ fun g => calc
              f g • V.action g x =
                  f g • V.action g ((y : V.Space) + (z : V.Space)) :=
                congrArg (fun t => f g • V.action g t) hx.symm
              _ = f g • (V.action g (y : V.Space) + V.action g (z : V.Space)) :=
                congrArg (fun t => f g • t) (map_add (V.action g) _ _)
              _ = _ := smul_add _ _ _)
          _ = 0 := by
            rw [integral_add (integrable_action_on_top μ f hf hComp V y)
              (integrable_action_on_top μ f hf hComp V z), hy, hz, add_zero]
      · let : Subsingleton V.Space := not_nontrivial_iff_subsingleton.mp hNontrivial
        exact Subsingleton.elim _ _
  intro V hFd hAdj x
  exact hAll _ V hFd rfl hAdj x

end Langlands.RealReductive
