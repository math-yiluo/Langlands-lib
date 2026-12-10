import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# A smallest nonzero submodule from an invariant Hermitian pairing

The orthogonal annihilator of the closure of a largest proper submodule on
one side of the pairing gives the smallest nonzero submodule on the other.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In the presence of an invariant Hilbert pairing, a largest proper
Harish-Chandra submodule on the second side gives a smallest nonzero one on
the first side. -/
def HermitianPairingSmallestSubmoduleStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G) (τ : HilbertRepresentation.{v, w'} G),
    IsAdmissibleLC π.action R.maximalCompact → IsAdmissibleLC τ.action R.maximalCompact →
    ∀ e : π.Space ≃ₗᵢ[ℂ] τ.Space,
      (∀ g x y, ⟪e (π.action g x), τ.action g y⟫_ℂ = ⟪e x, y⟫_ℂ) →
      let Sπ := GKStableSubspaces (harishChandraKAction R π.toFrechet)
        (harishChandraLieAction R π.toFrechet)
      let Sτ := GKStableSubspaces (harishChandraKAction R τ.toFrechet)
        (harishChandraLieAction R τ.toFrechet)
      ∀ W : Sτ, W < ⊤ → (∀ U : Sτ, U < ⊤ → U ≤ W) →
        ∃ V : Sπ, V ≠ ⊥ ∧ ∀ U : Sπ, U ≠ ⊥ → V ≤ U

omit [IsTopologicalGroup G] in
private theorem action_mul_inv_apply (π : HilbertRepresentation G) (g : G) (x : π.Space) :
    π.action g (π.action g⁻¹ x) = x := by
  change (π.action g * π.action g⁻¹) x = x
  rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

set_option maxHeartbeats 600000 in
theorem hermitianPairingSmallestSubmodule :
    HermitianPairingSmallestSubmoduleStatement.{u, v, w, w'} R := by
  intro π τ hadmπ hadmτ e hPair Sπ Sτ W hW hLargest
  let Hπ : Submodule ℂ π.Space := harishChandraSpace R π.toFrechet
  let Hτ : Submodule ℂ τ.Space := harishChandraSpace R τ.toFrechet
  let hHCπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let hHCτ := isHarishChandraModuleOf_harishChandra R τ.toFrechet
  let L : Submodule ℂ τ.Space := (W.val.map Hτ.subtype).topologicalClosure
  have hL : IsClosed (L : Set τ.Space) := Submodule.isClosed_topologicalClosure _
  have hLG : ∀ g y, y ∈ L → τ.action g y ∈ L :=
    topologicalClosure_map_invariant hadmτ hHCτ W.val W.prop.1 W.prop.2
  have hLproper : L ≠ ⊤ := by
    intro he
    have hRecovery : L.comap Hτ.subtype = W.val :=
      topologicalClosure_map_comap_eq hadmτ hHCτ W.val W.prop.1
    rw [he, Submodule.comap_top] at hRecovery
    exact hW.ne (Subtype.ext hRecovery.symm)
  let A : Submodule ℂ π.Space := Lᗮ.comap e.toLinearMap
  have hA : IsClosed (A : Set π.Space) := L.isClosed_orthogonal.preimage e.continuous
  have hAG : ∀ g x, x ∈ A → π.action g x ∈ A := by
    intro g x hx
    change e (π.action g x) ∈ Lᗮ
    apply (L.mem_orthogonal' _).2
    intro y hy
    calc
      ⟪e (π.action g x), y⟫_ℂ =
          ⟪e (π.action g x), τ.action g (τ.action g⁻¹ y)⟫_ℂ := by rw [action_mul_inv_apply]
      _ = ⟪e x, τ.action g⁻¹ y⟫_ℂ := hPair g x _
      _ = 0 := L.inner_left_of_mem_orthogonal (hLG g⁻¹ y hy) hx
  have hAne : A ≠ ⊥ := by
    intro he
    have hOrth : Lᗮ = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      have hx : e.symm y ∈ A := by
        change e (e.symm y) ∈ Lᗮ
        rwa [e.apply_symm_apply]
      rw [he, Submodule.mem_bot] at hx
      change y = 0
      simpa only [e.apply_symm_apply, map_zero] using congrArg e hx
    have hDouble := L.orthogonal_orthogonal_eq_closure
    rw [hOrth, Submodule.bot_orthogonal_eq_top, hL.submodule_topologicalClosure_eq] at hDouble
    exact hLproper hDouble.symm
  let V : Sπ :=
    ⟨A.comap Hπ.subtype, harishChandra_comap_invariant R π.toFrechet hHCπ A hA hAG⟩
  have hV : V ≠ ⊥ := by
    intro he
    have hDense := topologicalClosure_map_comap_harishChandraSpace
      (R := R) (π := π.toFrechet) hadmπ A hA hAG
    change (V.val.map Hπ.subtype).topologicalClosure = A at hDense
    rw [he] at hDense
    change ((⊥ : Submodule ℂ Hπ).map Hπ.subtype).topologicalClosure = A at hDense
    rw [Submodule.map_bot, isClosed_singleton.submodule_topologicalClosure_eq (s := ⊥)] at hDense
    exact hAne hDense.symm
  refine ⟨V, hV, fun U hU => ?_⟩
  let M : Submodule ℂ π.Space := (U.val.map Hπ.subtype).topologicalClosure
  have hM : IsClosed (M : Set π.Space) := Submodule.isClosed_topologicalClosure _
  have hMG : ∀ g x, x ∈ M → π.action g x ∈ M :=
    topologicalClosure_map_invariant hadmπ hHCπ U.val U.prop.1 U.prop.2
  let B : Submodule ℂ τ.Space := (M.map e.toLinearMap)ᗮ
  have hB : IsClosed (B : Set τ.Space) := Submodule.isClosed_orthogonal _
  have hBG : ∀ g y, y ∈ B → τ.action g y ∈ B := by
    intro g y hy
    apply (Submodule.mem_orthogonal _ _).2
    rintro _ ⟨x, hx, rfl⟩
    change ⟪e x, τ.action g y⟫_ℂ = 0
    calc
      ⟪e x, τ.action g y⟫_ℂ =
          ⟪e (π.action g (π.action g⁻¹ x)), τ.action g y⟫_ℂ := by rw [action_mul_inv_apply]
      _ = ⟪e (π.action g⁻¹ x), y⟫_ℂ := hPair g _ y
      _ = 0 := (M.map e.toLinearMap).inner_right_of_mem_orthogonal
        (Submodule.mem_map_of_mem (hMG g⁻¹ x hx)) hy
  have hBproper : B ≠ ⊤ := by
    intro he
    have hMap : M.map e.toLinearMap = ⊥ := (Submodule.orthogonal_eq_top_iff _).mp he
    have hMbot : M = ⊥ := (Submodule.map_eq_bot_iff (e := e.toLinearEquiv)).mp hMap
    have hRecovery : M.comap Hπ.subtype = U.val :=
      topologicalClosure_map_comap_eq hadmπ hHCπ U.val U.prop.1
    rw [hMbot, Submodule.comap_bot, Hπ.ker_subtype] at hRecovery
    exact hU (Subtype.ext hRecovery.symm)
  let Uτ : Sτ :=
    ⟨B.comap Hτ.subtype, harishChandra_comap_invariant R τ.toFrechet hHCτ B hB hBG⟩
  have hClosure : (Uτ.val.map Hτ.subtype).topologicalClosure = B :=
    topologicalClosure_map_comap_harishChandraSpace (R := R) (π := τ.toFrechet) hadmτ B hB hBG
  have hUτ : Uτ < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hDense : Hτ.topologicalClosure = ⊤ := (Submodule.dense_iff_topologicalClosure_eq_top).1
      (dense_harishChandraSpace R τ.toFrechet)
    rw [he] at hClosure
    change ((⊤ : Submodule ℂ Hτ).map Hτ.subtype).topologicalClosure = B at hClosure
    rw [Submodule.map_top, Hτ.range_subtype, hDense] at hClosure
    exact hBproper hClosure.symm
  have hBL : B ≤ L := by
    rw [← hClosure]
    exact Submodule.topologicalClosure_mono (Submodule.map_mono (hLargest Uτ hUτ))
  have hAM : A ≤ M := by
    intro x hx
    have hxDouble : x ∈ Mᗮᗮ := by
      apply (Mᗮ.mem_orthogonal _).2
      intro z hz
      have hzB : e z ∈ B := by
        apply (Submodule.mem_orthogonal _ _).2
        rintro _ ⟨y, hy, rfl⟩
        change ⟪e y, e z⟫_ℂ = 0
        rw [e.inner_map_map]
        exact M.inner_right_of_mem_orthogonal hy hz
      rw [← e.inner_map_map]
      exact L.inner_right_of_mem_orthogonal (hBL hzB) hx
    rwa [M.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq] at hxDouble
  have hRecovery : M.comap Hπ.subtype = U.val :=
    topologicalClosure_map_comap_eq hadmπ hHCπ U.val U.prop.1
  change A.comap Hπ.subtype ≤ U.val
  rw [← hRecovery]
  exact Submodule.comap_mono hAM

end Langlands.RealReductive
