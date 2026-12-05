import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.MeasureTheory.Group.Measure

/-! # Root factors on an orbit from factors on a covering chart -/

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

/-- Inversion of a commutative topological group, as a continuous group isomorphism. -/
def continuousInvEquiv (X : Type*) [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] :
    X ≃ₜ* X :=
  { MulEquiv.inv X with
    continuous_toFun := continuous_inv
    continuous_invFun := continuous_inv }

/-- Let `b` be a function on a commutative topological group `Y` that is nonzero almost
everywhere for every Haar measure, and `Ψ : X ≃ Y` a continuous isomorphism. Then for every Haar
measure on `X` and every `s ∈ X`, almost every `x` has `b((Ψ(s x))⁻¹) ≠ 0`. -/
theorem ae_ne_zero_inv_translate {X Y : Type*} [CommGroup X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] [CommGroup Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsHaarMeasure] (Ψ : X ≃ₜ* Y) (b : Y → ℂ)
    (hb : ∀ (ν : Measure Y) [ν.IsHaarMeasure], ∀ᵐ y ∂ν, b y ≠ 0) (s : X) :
    ∀ᵐ x ∂μ, b (Ψ (s * x))⁻¹ ≠ 0 := by
  let φ : X ≃ₜ* Y := Ψ.trans (continuousInvEquiv Y)
  have : (μ.map φ).IsHaarMeasure := φ.isHaarMeasure_map μ
  have h : ∀ᵐ x ∂μ, b (φ x) ≠ 0 := ae_of_ae_map φ.continuous.aemeasurable (hb (μ.map φ))
  have h' : ∀ᵐ x ∂μ.map (fun x => s * x), b (φ x) ≠ 0 := by
    rw [map_mul_left_eq_self μ s]
    exact h
  exact ae_of_ae_map (measurable_const_mul s).aemeasurable h'

/-- **Root factors on an orbit from a covering chart.** Let `twist : X → O` be a surjective
local homeomorphism from a commutative topological group whose fibres are translates by a finite
set `S`. Suppose that a continuous function `ℓ` on `X` is almost everywhere nonzero after every
translation, that `dens ∘ twist = hh · ℓ²` with `hh` continuous, and that for every index `w`
and every point `x₀` there are a neighbourhood `U` of `x₀`, an `ε₁ > 0`, a continuous shifted
factor `f` with `f(x, 0) = ℓ(x)` and `|ℓ(x)| ≤ 2 |f(x, ε)|` on `[0, ε₁)`, and a function `G`
continuous on `U × [0, ε₁)` with `ℓ(x) f(x, ε) term_w(twist x, ε) = G(x, ε)` wherever
`ℓ(x) ≠ 0` and `0 < ε < ε₁`. Suppose finally that every conull open set of `X` maps to a set
carrying almost every point of `O` (`hae`). Then near every point of `O` the function `ℓ ∘ κ`,
for a local inverse `κ` of `twist`, is a single root factor with exponent one and ratio bound
`2` for all the terms `term_w`, `w` ranging over a finite set. -/
theorem exists_poleData_of_chart
    {X O W : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
    [TopologicalSpace O] [Finite W] [MeasurableSpace X] [MeasurableSpace O] {μX : Measure X} {μO : Measure O}
    (twist : X → O) (htwist : IsLocalHomeomorph twist) (hsurj : Function.Surjective twist)
    (S : Set X) (hS : S.Finite) (hfib : ∀ x y, twist x = twist y → ∃ s ∈ S, x = s * y)
    (hae : ∀ E : Set X, IsOpen E → (∀ᵐ z ∂μX, z ∈ E) → ∀ P : O → Prop,
      (∀ z ∈ E, P (twist z)) → ∀ᵐ ω ∂μO, P ω)
    (ℓx hh : X → ℂ) (hℓc : Continuous ℓx) (hℓae : ∀ s, ∀ᵐ y ∂μX, ℓx (s * y) ≠ 0)
    (hhc : Continuous hh) (dens : O → ℂ) (hdens : ∀ x, dens (twist x) = hh x * ℓx x ^ 2)
    (term : W → O → ℝ → ℂ)
    (hloc : ∀ (w : W) (x₀ : X), ∃ (U : Set X) (ε₁ : ℝ) (Gf f : X × ℝ → ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧ Continuous f ∧
      (∀ x, f (x, 0) = ℓx x) ∧ (∀ x, ∀ ε ∈ Set.Ico 0 ε₁, ‖ℓx x‖ ≤ 2 * ‖f (x, ε)‖) ∧
      ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁, ℓx x ≠ 0 →
        ℓx x * f (x, ε) * term w (twist x) ε = Gf (x, ε))
    (ω₀ : O) :
    ∃ N₀ ∈ 𝓝 ω₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ (r : ℕ) (e : Fin r → ℕ) (B : ℝ) (ℓ : Fin r → O → ℂ)
        (f : W → Fin r → O → ℝ → ℂ) (h : O → ℂ) (g : W → O → ℝ → ℂ),
        (∀ w j, ContinuousOn (fun x : O × ℝ => f w j x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
        (∀ w j, ∀ ω ∈ N₀, f w j ω 0 = ℓ j ω) ∧
        (∀ w j, ∀ ω ∈ N₀, ∀ ε ∈ Set.Ioo 0 ε₀, ‖ℓ j ω‖ ≤ B * ‖f w j ω ε‖) ∧
        ContinuousOn h N₀ ∧
        (∀ w, ContinuousOn (fun x : O × ℝ => g w x.1 x.2) (N₀ ×ˢ Set.Ico 0 ε₀)) ∧
        (∀ᵐ ω ∂μO, ω ∈ N₀ →
          (∀ j, ℓ j ω ≠ 0) ∧
          dens ω = h ω * (∏ j, ℓ j ω ^ (2 * e j)) ∧
          ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w,
            g w ω ε = (∏ j, (ℓ j ω * f w j ω ε) ^ e j) * term w ω ε) := by
  obtain ⟨x₀, rfl⟩ := hsurj ω₀
  obtain ⟨e, hx₀, he⟩ := htwist x₀
  choose U ε₁ Gf f hUo hx₀U hε₁ hGf hf hf0 hbd hid using fun w => hloc w x₀
  -- a common positive radius
  obtain ⟨ε₀, hε₀, hε₀le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w, ε₀ ≤ ε₁ w := by
    rcases isEmpty_or_nonempty W with hW | hW
    · exact ⟨1, one_pos, fun w => isEmptyElim w⟩
    · obtain ⟨w₀, hw₀⟩ := Finite.exists_min ε₁
      exact ⟨ε₁ w₀, hε₁ w₀, hw₀⟩
  -- the chart neighbourhood
  set N₀ : Set O := e.target ∩ e.symm ⁻¹' ⋂ w, U w with hN₀
  have hN₀o : IsOpen N₀ := e.isOpen_inter_preimage_symm (isOpen_iInter_of_finite hUo)
  have hκ : ∀ ω ∈ N₀, twist (e.symm ω) = ω := fun ω hω => by
    rw [he]
    exact e.right_inv hω.1
  have hκU : ∀ ω ∈ N₀, ∀ w, e.symm ω ∈ U w := fun ω hω w => Set.mem_iInter.mp hω.2 w
  have hω₀ : twist x₀ ∈ N₀ := by
    have hmem : e x₀ ∈ e.target := e.map_source hx₀
    have hinv : e.symm (e x₀) = x₀ := e.left_inv hx₀
    rw [he]
    exact ⟨hmem, by rw [Set.mem_preimage, hinv]; exact Set.mem_iInter.mpr hx₀U⟩
  have hκc : ContinuousOn e.symm N₀ := e.continuousOn_symm.mono Set.inter_subset_left
  have hpair : ContinuousOn (fun x : O × ℝ => (e.symm x.1, x.2)) (N₀ ×ˢ Set.Ico 0 ε₀) :=
    (hκc.comp continuousOn_fst fun x hx => hx.1).prodMk continuousOn_snd
  refine ⟨N₀, hN₀o.mem_nhds hω₀, ε₀, hε₀, 1, fun _ => 1, 2, fun _ ω => ℓx (e.symm ω),
    fun w _ ω ε => f w (e.symm ω, ε), fun ω => hh (e.symm ω),
    fun w ω ε => Gf w (e.symm ω, ε), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    exact (hf w).comp_continuousOn hpair
  · intro w _ ω _
    exact hf0 w _
  · intro w _ ω _ ε hε
    exact hbd w _ ε ⟨hε.1.le, lt_of_lt_of_le hε.2 (hε₀le w)⟩
  · exact hhc.comp_continuousOn hκc
  · intro w
    refine (hGf w).comp hpair fun x hx => ⟨hκU x.1 hx.1 w, hx.2.1, ?_⟩
    exact lt_of_lt_of_le hx.2.2 (hε₀le w)
  · -- the conull open set of parameters whose translates avoid the zeros of `ℓ`
    set E : Set X := ⋂ s ∈ S, {z | ℓx (s * z) ≠ 0} with hE
    have hEo : IsOpen E := hS.isOpen_biInter fun s _ =>
      isOpen_ne_fun (hℓc.comp (continuous_const.mul continuous_id)) continuous_const
    have hEae : ∀ᵐ z ∂μX, z ∈ E := by
      have h := (eventually_all_finite hS).mpr fun s _ => hℓae s
      filter_upwards [h] with z hz
      exact Set.mem_iInter₂.mpr hz
    refine hae E hEo hEae _ fun z hz hzN => ?_
    obtain ⟨s, hs, hsz⟩ := hfib _ _ (hκ _ hzN)
    have hℓ : ℓx (e.symm (twist z)) ≠ 0 := by
      rw [hsz]
      exact Set.mem_iInter₂.mp hz s hs
    refine ⟨fun _ => hℓ, ?_, ?_⟩
    · simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
      rw [← hκ _ hzN, hdens, hκ _ hzN]
    · intro ε hε w
      simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, pow_one]
      have hid' := hid w _ (hκU _ hzN w) ε ⟨hε.1, lt_of_lt_of_le hε.2 (hε₀le w)⟩ hℓ
      rw [hκ _ hzN] at hid'
      exact hid'.symm

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
