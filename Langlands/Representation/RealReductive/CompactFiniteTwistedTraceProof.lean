import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Representation.KFiniteDual
import Langlands.Representation.RealReductive.CompactFiniteTwistedTraceStatement

/-! # Proof of integrated twisted trace for a test of finite left translation span -/

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean
open scoped CompactlySupported Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

universe v w

/-- A compactly supported test of finite left translation span integrates to a finite-rank
operator with `K`-finite image. -/
theorem compactFiniteIntegratedOperator {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (V : HilbertRepresentation.{v, w} G) (K H : Subgroup G)
    (hKH : K ≤ H) (hadm : IsAdmissibleLC V.action K)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (f : G → ℂ)
    (hf : Continuous (fun h : H => f h)) (hfc : HasCompactSupport (fun h : H => f h))
    (hfg : (Submodule.span ℂ (Set.range fun k : K => fun h : H => f ((k : G)⁻¹ * h))).FG) :
    ∃ T : V.Space →L[ℂ] V.Space, HasIntegratedOperator V.action H μ f T ∧
      FiniteDimensional ℂ T.toLinearMap.range ∧
      T.toLinearMap.range ≤ kFiniteVectors (linearRepresentation V.action) K := by
  classical
  let j : K →* H := Subgroup.inclusion hKH
  let ρ := (Langlands.CompactRepresentativeWeights.leftRegular (K := H)).comp j
  let fH : C(H, ℂ) := ⟨fun h => f h, hf⟩
  let S := FiniteVectors.orbitSubrepresentation ρ fH
  let D := S.toSubmodule
  let W := Submodule.span ℂ (Set.range fun k : K => fun h : H => f ((k : G)⁻¹ * h))
  have hD (u : D) : (u.val : H → ℂ) ∈ W ∧ HasCompactSupport (u.val : H → ℂ) := by
    obtain ⟨a, ha⟩ := u
    change (a : H → ℂ) ∈ W ∧ HasCompactSupport (a : H → ℂ)
    have hu : a ∈ FiniteVectors.orbitSpan ρ fH := ha
    clear ha
    induction hu using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k, rfl⟩ := ha
      exact ⟨Submodule.subset_span ⟨k, rfl⟩, hfc.comp_homeomorph (Homeomorph.mulLeft (j k)⁻¹)⟩
    | zero => exact ⟨W.zero_mem, HasCompactSupport.zero⟩
    | add a b _ _ ha hb => exact ⟨W.add_mem ha.1 hb.1, ha.2.add hb.2⟩
    | smul c a _ ha => exact ⟨W.smul_mem c ha.1, ha.2.smul_left⟩
  have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional _).mp hfg
  let ι : D →ₗ[ℂ] W := {
    toFun := fun u => ⟨u.val, (hD u).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ S.toSubmodule := FiniteDimensional.of_injective ι fun x y h =>
    Subtype.ext (ContinuousMap.ext fun g => congrFun (congrArg (fun q : W => q.val) h) g)
  have : Module.Free ℂ S.toSubmodule := Module.Free.of_divisionRing ℂ S.toSubmodule
  let b := Module.finBasis ℂ S.toSubmodule
  let τ := KFiniteDual.subMatrix S
  have hτ : Continuous τ := by
    apply continuous_matrix
    intro i l
    let a (k : K) : D := S.toRepresentation k (b l)
    have ha : Continuous a := by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      have hj : Continuous j := continuous_subtype_val.subtype_mk _
      exact (b l).val.continuous.comp (((hj.comp continuous_fst).inv).mul continuous_snd)
    change Continuous (fun k : K => KFiniteDual.subMatrix S k i l)
    simp only [KFiniteDual.subMatrix_apply, ← Module.Basis.coord_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp ha
  let π := V.action.comp H.subtype
  have hπ : IsContinuousRepresentation π :=
    V.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)
  let intoCompact : D →ₗ[ℂ] C_c(H, ℂ) := {
    toFun := fun u => ⟨u.val, (hD u).2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let A := (integratedCompactSupportAction π hπ μ).comp intoCompact
  have hA (k : K) (u : D) (x : V.Space) :
      A (S.toRepresentation k u) x = V.action (k : G) (A u x) := by
    change (∫ h : H, u.val ((j k)⁻¹ * h) • π h x ∂μ) =
      π (j k) (∫ h : H, u.val h • π h x ∂μ)
    have hi : Integrable (fun h : H => u.val h • π h x) μ :=
      integrable_compactSupport_action π hπ μ (intoCompact u) x
    rw [← (π (j k)).integral_comp_comm hi,
      ← integral_mul_left_eq_self (fun h : H => u.val ((j k)⁻¹ * h) • π h x) (j k)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun h => by
      simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]
  let atX (x : V.Space) : (V.Space →L[ℂ] V.Space) →ₗ[ℂ] V.Space := {
    toFun := fun C => C x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let L (x : V.Space) : (Fin (Module.finrank ℂ D) → ℂ) →ₗ[ℂ] V.Space :=
    (atX x).comp (A.comp b.equivFun.symm.toLinearMap)
  have hL (x : V.Space) : L x ∈ intertwiners V.action K _ τ := by
    intro k y
    change A (b.equivFun.symm (τ k *ᵥ y)) x = V.action (k : G) (A (b.equivFun.symm y) x)
    rw [← KFiniteDual.coordRep_apply]
    have hCoord := KFiniteDual.equivFun_symm_coordRep S k y
    change b.equivFun.symm (KFiniteDual.coordRep S k y) =
      S.toRepresentation k (b.equivFun.symm y) at hCoord
    rw [hCoord, hA]
  let u : D := ⟨fH, FiniteVectors.self_mem_orbitSpan ρ fH⟩
  let ev : intertwiners V.action K _ τ →ₗ[ℂ] V.Space := {
    toFun := fun T => T.val (b.equivFun u)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ (intertwiners V.action K _ τ) := hadm _ _ hτ
  let T := A u
  have hEval (x : V.Space) : L x (b.equivFun u) = T x := by
    change A (b.equivFun.symm (b.equivFun u)) x = A u x
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨T, fun x => ⟨integrable_compactSupport_action π hπ μ (intoCompact u) x, rfl⟩,
    ?_, ?_⟩
  · apply Submodule.finiteDimensional_of_le (S₂ := ev.range)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨L x, hL x⟩, hEval x⟩
  · rintro _ ⟨x, rfl⟩
    rw [mem_kFiniteVectors_iff]
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => V.action k (T x)))
    apply Submodule.finiteDimensional_of_le (S₂ := (L x).range)
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    rw [← hEval x]
    exact ⟨τ k *ᵥ b.equivFun u, hL x k (b.equivFun u)⟩

theorem compactFiniteTwistedTrace : CompactFiniteTwistedTraceStatement.{v, w} := by
  intro G _ _ _ V K H hKH hadm _ _ μ _ _ f hf hfc hfg B
  obtain ⟨T, hT, hFinite, _⟩ := compactFiniteIntegratedOperator V K H hKH hadm μ f hf hfc hfg
  have : CompleteSpace T.toLinearMap.range := FiniteDimensional.complete ℂ _
  have hTrace : IsTraceClass (T.comp B) :=
    (operatorTrace_finite_compression T.toLinearMap.range.subtypeL (T.rangeRestrict.comp B)).1
  exact ⟨operatorTrace (T.comp B), T.comp B, hTrace, rfl, fun x => hT (B x)⟩

end Langlands.RealReductive
