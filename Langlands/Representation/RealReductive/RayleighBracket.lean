import Langlands.Analysis.RayleighEigenvectorFilter
import Langlands.Representation.RealReductive.RayleighTraceObstruction

/-! # Shrinking Lie brackets and the obstruction to unit eigenvectors -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Filter _root_.Topology
open scoped TensorProduct

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {d : ℕ} {Y : Module.Basis (Fin d) ℝ R.lieAlgebra} {s : Fin d → ℝ}
  {N V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : RayleighSystem N (Fin d) V H} {P : Filter N} {L : N → V →ₗ[ℝ] W}
variable [Module ℂ V]
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι𝔤" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- Total absolute size of the structure constants in trace coordinates. -/
def rayleighBracketConstant (Y : Module.Basis (Fin d) ℝ R.lieAlgebra) : ℝ :=
  ∑ i, ∑ j, ∑ k, |R.lieTraceForm (Y k) ⁅Y i, Y j⁆|

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem scaled_commutator (hY : InfinitesimalBound.IsAdapted Y s)
    (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (i j : Fin d) (n : N) (u : V) :
    D.op i n (D.op j n u) - D.op j n (D.op i n u) =
      ∑ k, (z n * (R.lieTraceForm (Y k) ⁅Y i, Y j⁆ : ℂ)) • D.op k n u := by
  let π := φ.toLieHom.comp ι𝔤
  have hlie (X Z : R.lieAlgebra) : π ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Z⁆) =
      π ((1 : ℂ) ⊗ₜ[ℝ] X) * π ((1 : ℂ) ⊗ₜ[ℝ] Z) - π ((1 : ℂ) ⊗ₜ[ℝ] Z) * π ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  have hsum (X : R.lieAlgebra) : π ((1 : ℂ) ⊗ₜ[ℝ] X) =
      ∑ k, (R.lieTraceForm (Y k) X : ℂ) • π ((1 : ℂ) ⊗ₜ[ℝ] Y k) := by
    conv_lhs => rw [← Y.sum_repr X]
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [R.one_tmul_smul, map_smul, repr_eq_lieTraceForm hY.orthonormal]
  have h (k : Fin d) (v : V) : D.op k n v = z n • π ((1:ℂ) ⊗ₜ[ℝ] Y k) v := hop k n v
  calc
    _ = z n • z n • π ((1:ℂ) ⊗ₜ[ℝ] ⁅Y i, Y j⁆) u := by
      simp only [hlie, LinearMap.sub_apply, Module.End.mul_apply, smul_sub, h, map_smul]
    _ = _ := by
      simp only [hsum ⁅Y i, Y j⁆, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul, smul_comm (z n) (R.lieTraceForm (Y k) ⁅Y i, Y j⁆ : ℂ)]

/-- The commutator estimate holds in any complex homogeneous seminorm
obtained from a real linear test, even after applying an arbitrary word. -/
theorem bracketBound_of_scaled_action (hY : InfinitesimalBound.IsAdapted Y s)
    (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (n : N) (J : V →ₗ[ℝ] W) (hnorm : ∀ (c : ℂ) v, ‖J (c • v)‖ = ‖c‖ * ‖J v‖) :
    D.BracketBound n J (‖z n‖ * rayleighBracketConstant Y) := by
  intro u w M hM i j
  have hw (c : ℂ) (v : V) : D.word n w (c • v) = c • D.word n w v := by
    clear hM
    induction w with
    | nil => rfl
    | cons k w ih =>
      rw [D.word_cons, D.word_cons, ih, hop, map_smul, hop, smul_comm]
  have hm := (norm_nonneg _).trans (hM i)
  let b := fun i j => ∑ k, |R.lieTraceForm (Y k) ⁅Y i, Y j⁆|
  have hb : b i j ≤ rayleighBracketConstant Y := by
    calc
      _ ≤ ∑ t, b i t := Finset.single_le_sum (f := b i) (by unfold b; intros; positivity)
        (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun r => ∑ t, b r t) (by unfold b; intros; positivity)
        (Finset.mem_univ _)
  rw [scaled_commutator hY φ z hop, map_sum, map_sum]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg (z n))) hm)
  simp only [b, Finset.mul_sum, Finset.sum_mul, hw, hnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (by positivity)

variable [IsScalarTower ℝ ℂ V]

/-- The translated lower bounds exclude normalized eigenvectors whose
auxiliary tests tend to zero when the Lie action is scaled down. -/
theorem false_of_scaled_rayleigh_eigenvectors [P.NeBot]
    (hY : InfinitesimalBound.IsAdapted Y s) (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V) (z : N → ℂ)
    (hop : ∀ i n v, D.op i n v = z n • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (hnorm : ∀ (c : ℂ) v, ‖D.incl (c • v)‖ = ‖c‖ * ‖D.incl v‖)
    (hφ : ∀ u ∈ R.envelopingCenter, ∃ c : ℂ, ∀ v, φ u v = c • v)
    (hz : Tendsto z P (𝓝 0)) {e : N → ℝ} (he : Tendsto e P (𝓝 0))
    (hmin : ∀ g : G, ∃ C : ℝ, ∀ᶠ n in P, ∀ v,
      ‖D.incl v‖ ^ 2 ≤ e n * ‖D.incl v‖ ^ 2 + translatedRayleighEnergy Y D g n v +
        C * ‖L n v‖ ^ 2)
    (hL : ∀ n (c : ℂ) v, ‖L n (c • v)‖ = ‖c‖ * ‖L n v‖)
    (hE : ∀ᶠ n in P, D.EnergyBound n (L n)) {v : N → V} {b : N → ℝ}
    (hu : ∀ᶠ n in P, ‖D.incl (v n)‖ = 1)
    (hb : Tendsto b P (𝓝 1)) (hv : ∀ᶠ n in P, D.laplace n (v n) = b n • v n)
    (hl : Tendsto (fun n => L n (v n)) P (𝓝 0)) : False := by
  have hδ := hz.norm.mul_const (rayleighBracketConstant Y)
  rw [norm_zero, zero_mul] at hδ
  have ht := RayleighSystem.tendsto_unitFilter_of_eigenvectors hu hb hv hδ
    (.of_forall fun n => bracketBound_of_scaled_action hY φ z hop n D.incl hnorm)
    (.of_forall fun n => bracketBound_of_scaled_action hY φ z hop n (L n) (hL n)) hE hl
  exact ht.neBot.ne (unitFilter_eq_bot_of_translatedRayleighEnergy hY φ z hop hnorm hφ hz he hmin)

end Langlands.RealReductive.RealReductiveGroup
