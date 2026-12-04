import Langlands.Shimura.Unitary.HarrisUnitaryCasimir
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Langlands.Representation.Archimedean.HilbertSubmoduleAction

/-!
# The Casimir operator on the smooth vectors of an irreducible summand

Let `Δ` be a subgroup of the norm-one group `G¹` with compact quotient, `π` a Lie action on the
smooth functions `S∞` that differentiates right translation, and `H` a closed subspace of a
square-integrable realization that is invariant and topologically irreducible under right
translation. This file proves that the Casimir operator `Ω` (`harrisUnitaryCasimir π`) acts by
one scalar on all smooth functions whose square-integrable class lies in `H`
(`exists_harrisUnitaryCasimir_eq_smul`).

The proof is Segal's argument: `π(X)` has the formal adjoint `π(σ X)` for the involution `σ`
defining the real form (`inner_smoothEmbedding_lie`), so `Ω` has a formal adjoint; `Ω`
commutes with right translation (`harrisUnitaryCasimir_comm`); Schur's lemma for operators
with a formal adjoint (`FormalAdjointCommutant.exists_eq_smul_of_formalAdjoint_commute`),
transported along the injective map of the smooth functions into `H`
(`FormalAdjointCommutant.exists_eq_smul_of_embedding`), gives the scalar.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean.FormalAdjointCommutant

/-- **Schur's lemma with a formal adjoint, along an embedding.** Let `ρ` be a topologically
irreducible unitary representation on a complex Hilbert space `E`, and `j : V → E` an injective
linear map intertwining operators `σ g` on `V` with `ρ g`. A linear operator `D` on `V` with a
formal adjoint `D'` for the inner product pulled back by `j`, commuting with every `σ g`, is a
scalar. -/
theorem exists_eq_smul_of_embedding {G E V : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (E →L[ℂ] E)) (hunit : ∀ g v w, ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible ρ) (σ : G → V →ₗ[ℂ] V) (j : V →ₗ[ℂ] E)
    (hj : Function.Injective j) (hjσ : ∀ g v, j (σ g v) = ρ g (j v))
    (D D' : V →ₗ[ℂ] V) (hadj : ∀ v w, ⟪j (D v), j w⟫_ℂ = ⟪j v, j (D' w)⟫_ℂ)
    (hcomm : ∀ g v, D (σ g v) = σ g (D v)) :
    ∃ c : ℂ, ∀ v, D v = c • v := by
  by_cases hW : LinearMap.range j = ⊥
  · have h0 : ∀ v : V, v = 0 := by
      intro v
      apply hj
      have hv : j v ∈ LinearMap.range j := LinearMap.mem_range_self j v
      rw [hW, Submodule.mem_bot] at hv
      rw [hv, map_zero]
    exact ⟨0, fun v => by rw [h0 (D v), h0 v, smul_zero]⟩
  · let e : V ≃ₗ[ℂ] LinearMap.range j := LinearEquiv.ofInjective j hj
    have he : ∀ v, (e v : E) = j v := fun _ => rfl
    have hsymm : ∀ w : LinearMap.range j, j (e.symm w) = w := fun w => by
      rw [← he, e.apply_symm_apply]
    have hWinv : ∀ g, ∀ w ∈ LinearMap.range j, ρ g w ∈ LinearMap.range j := by
      rintro g _ ⟨v, rfl⟩
      exact ⟨σ g v, hjσ g v⟩
    let DW : LinearMap.range j →ₗ[ℂ] LinearMap.range j :=
      e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap
    let DW' : LinearMap.range j →ₗ[ℂ] LinearMap.range j :=
      e.toLinearMap ∘ₗ D' ∘ₗ e.symm.toLinearMap
    have hDW : ∀ w, (DW w : E) = j (D (e.symm w)) := fun w => he _
    have hDW' : ∀ w, (DW' w : E) = j (D' (e.symm w)) := fun w => he _
    obtain ⟨c, hc⟩ := exists_eq_smul_of_formalAdjoint_commute ρ hunit hirr
      (LinearMap.range j) hWinv hW DW DW' (fun v w => by
        rw [hDW, hDW']
        have := hadj (e.symm v) (e.symm w)
        rwa [hsymm, hsymm] at this) (fun g w => by
        have h1 : e.symm ⟨ρ g w, hWinv g w w.2⟩ = σ g (e.symm w) := by
          apply e.injective
          apply Subtype.ext
          rw [e.apply_symm_apply, he, hjσ, hsymm]
        rw [hDW, hDW, h1, hcomm, hjσ])
    refine ⟨c, fun v => hj ?_⟩
    have h := hc (e v)
    rw [hDW, e.symm_apply_apply, he] at h
    rw [h, map_smul]

end Langlands.Archimedean.FormalAdjointCommutant

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "E" => harrisUnitaryMatrixUnit n I

variable {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R" => harrisUnitarySmoothRightAction n I d Δ

local instance harrisUnitarySmoothCasimirAddCommGroup : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ)}

/-- **Formal adjoint of the Lie action.** For the square-integrable inner product, the formal
adjoint of `π(X)` on smooth functions is `π(σ X)`, where `σ` is the involution defining the
real form (`harrisUnitaryLieInvolution`). -/
theorem inner_smoothEmbedding_lie [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (X : 𝔤¹) (f h : S∞) :
    ⟪L.smoothEmbedding (π X f), L.smoothEmbedding h⟫_ℂ =
      ⟪L.smoothEmbedding f, L.smoothEmbedding (π (harrisUnitaryLieInvolution d X) h)⟫_ℂ := by
  have key : ∀ X : 𝔤¹, ∀ f h : S∞,
      ⟪L.smoothEmbedding (π X f), L.smoothEmbedding h⟫_ℂ =
        ⟪L.smoothEmbedding f, L.smoothEmbedding (π (harrisUnitaryLieInvolution d X) h)⟫_ℂ := by
    refine harrisUnitaryRealForm_induction (d := d) hn ?_ ?_ ?_ ?_
    · intro X hX f h
      rw [(mem_harrisUnitaryRealForm_iff d X).mp hX, map_neg, LinearMap.neg_apply, map_neg,
        inner_neg_right]
      exact eq_neg_of_add_eq_zero_left (inner_smoothEmbedding_lie_add hπ hX L f h)
    · intro f h
      simp only [harrisUnitaryLieInvolution_zero, map_zero, LinearMap.zero_apply,
        inner_zero_left, inner_zero_right]
    · intro X Y hX hY f h
      rw [harrisUnitaryLieInvolution_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right, hX, hY]
    · intro c X hX f h
      rw [harrisUnitaryLieInvolution_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, map_smul, inner_smul_left, inner_smul_right, hX,
        starRingEnd_apply]
  exact key X f h

/-- The formal adjoint of the Casimir operator. -/
theorem inner_smoothEmbedding_casimir [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) (f h : S∞) :
    ⟪L.smoothEmbedding (harrisUnitaryCasimir π f), L.smoothEmbedding h⟫_ℂ =
      ⟪L.smoothEmbedding f, L.smoothEmbedding ((∑ i, ∑ a, ∑ b,
        π (harrisUnitaryLieInvolution d (E i b a)) *
          π (harrisUnitaryLieInvolution d (E i a b))) h)⟫_ℂ := by
  simp only [harrisUnitaryCasimir, LinearMap.sum_apply, Module.End.mul_apply, map_sum,
    sum_inner, inner_sum, inner_smoothEmbedding_lie hn hπ L]

/-- A Lie action differentiating right translation preserves the smooth functions whose class
lies in a closed invariant subspace; so does every operator in the algebra it generates. -/
private theorem casimir_mem [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (A B : I → Fin n → Fin n → 𝔤¹)
    {f : S∞} (hf : L.smoothEmbedding f ∈ H) :
    L.smoothEmbedding ((∑ i, ∑ a, ∑ b, π (A i a b) * π (B i a b)) f) ∈ H := by
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => smoothEmbedding_lie_mem hn hπ L hHc hHi _
      (smoothEmbedding_lie_mem hn hπ L hHc hHi _ hf)

/-- **The Casimir operator is a scalar on an irreducible summand.** If `H` is a nonzero closed
subspace of a square-integrable realization, invariant under right translation and with no
closed invariant subspaces other than `0` and `H`, then the Casimir operator acts by one scalar
`c` on every smooth function whose class lies in `H`. -/
theorem exists_harrisUnitaryCasimir_eq_smul [CompactSpace Q] (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) {H : Submodule ℂ (Lp ℂ 2 L.measure)}
    (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (hH0 : H ≠ ⊥)
    (hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H) :
    ∃ c : ℂ, ∀ f : S∞, L.smoothEmbedding f ∈ H → harrisUnitaryCasimir π f = c • f := by
  have : CompleteSpace H := hHc.completeSpace_coe
  let ρ := invariantSubmoduleRepresentation L.rightAction H (fun g x => hHi g x x.2)
  have hunit : ∀ g (v w : H), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ :=
    fun g v w => L.inner_preserving g v w
  have hirr : IsTopologicallyIrreducible ρ := by
    refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hH0, fun W hWc hWi => ?_⟩
    have hTc : IsClosed ((W.map H.subtype : Submodule ℂ (Lp ℂ 2 L.measure)) :
        Set (Lp ℂ 2 L.measure)) := by
      rw [Submodule.map_coe]
      exact hHc.isClosedEmbedding_subtypeVal.isClosedMap _ hWc
    have hTi : ∀ g f, f ∈ W.map H.subtype → L.rightAction g f ∈ W.map H.subtype := by
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨ρ g w, hWi g w hw, rfl⟩
    rcases hHirr _ (Submodule.map_subtype_le H W) hTc hTi with h | h
    · left
      apply Submodule.map_injective_of_injective H.injective_subtype
      rw [h, Submodule.map_bot]
    · right
      apply Submodule.map_injective_of_injective H.injective_subtype
      rw [h, Submodule.map_subtype_top]
  let V : Submodule ℂ S∞ := H.comap L.smoothEmbedding
  have hRV : ∀ g, ∀ f ∈ V, R g f ∈ V := by
    intro g f hf
    change L.smoothEmbedding (R g f) ∈ H
    rw [L.smoothEmbedding_equivariant]
    exact hHi _ _ hf
  let σ : G¹ → V →ₗ[ℂ] V := fun g => (R g).restrict (hRV g)
  let j : V →ₗ[ℂ] H := LinearMap.codRestrict H (L.smoothEmbedding ∘ₗ V.subtype) fun f => f.2
  have hj : Function.Injective j := by
    intro f₁ f₂ h
    exact Subtype.ext (L.smoothEmbedding_injective (congrArg Subtype.val h))
  have hjσ : ∀ g v, j (σ g v) = ρ g (j v) := fun g v =>
    Subtype.ext (L.smoothEmbedding_equivariant g v)
  let Ω' : Module.End ℂ S∞ := ∑ i, ∑ a, ∑ b,
    π (harrisUnitaryLieInvolution d (E i b a)) * π (harrisUnitaryLieInvolution d (E i a b))
  have hΩV : ∀ f ∈ V, harrisUnitaryCasimir π f ∈ V := fun f hf =>
    casimir_mem hn hπ L hHc hHi _ _ hf
  have hΩ'V : ∀ f ∈ V, Ω' f ∈ V := fun f hf => casimir_mem hn hπ L hHc hHi _ _ hf
  let D : V →ₗ[ℂ] V := (harrisUnitaryCasimir π).restrict hΩV
  let D' : V →ₗ[ℂ] V := Ω'.restrict hΩ'V
  have hadj : ∀ v w, ⟪j (D v), j w⟫_ℂ = ⟪j v, j (D' w)⟫_ℂ := fun v w =>
    inner_smoothEmbedding_casimir hn hπ L v w
  have hcomm : ∀ g v, D (σ g v) = σ g (D v) := by
    intro g v
    apply Subtype.ext
    have hR : ∀ X, R g * π X = π (HarrisUnitaryGroup.adjoint n I d g X) * R g := fun X =>
      LinearMap.ext fun f => smoothRightAction_lie hn hπ g X f
    exact (LinearMap.congr_fun (harrisUnitaryCasimir_comm π g (R g) hR) v).symm
  obtain ⟨c, hc⟩ := FormalAdjointCommutant.exists_eq_smul_of_embedding ρ hunit hirr σ j hj hjσ
    D D' hadj hcomm
  exact ⟨c, fun f hf => congrArg Subtype.val (hc ⟨f, hf⟩)⟩

end Langlands.Shimura
