import Langlands.Analysis.RayleighWeak
import Langlands.Representation.RealReductive.RayleighPolynomialBound

/-! # A power estimate on the common domain of infinitesimal operators -/

set_option autoImplicit false
noncomputable section

open Filter _root_.Topology
open scoped RealInnerProductSpace
namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis
open scoped TensorProduct

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {d : ℕ} {Y : Module.Basis (Fin d) ℝ R.lieAlgebra} {s : Fin d → ℝ}
  {V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {D : RayleighSystem Unit (Fin d) V H} {J : V →ₗ[ℝ] W}
  {T : Module.End ℝ V}

/-- The weak data for each translate have the original norm, the expected
adjoint energy, and a test norm controlled uniformly for that translate. -/
def HasWeakRayleighTranslates (Y : Module.Basis (Fin d) ℝ R.lieAlgebra)
    (D : RayleighSystem Unit (Fin d) V H) (J : V →ₗ[ℝ] W) (T : Module.End ℝ V) : Prop :=
  ∀ g : G, ∃ C : ℝ, ∀ v, ∃ (w : H) (y : Fin d → H) (F : W),
    D.WeakData J T w y F ∧ ‖w‖ = ‖D.incl v‖ ∧
    (∑ i, ‖y i‖ ^ 2) = translatedRayleighEnergy Y D g () v ∧ ‖F‖ ^ 2 ≤ C * ‖J v‖ ^ 2

variable [Module ℂ V] [IsScalarTower ℝ ℂ V]
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "ι𝔤" => UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra)

/-- A fixed power of one plus the sum of squares suffices to control the
ambient norm by the test norm, under weak translation and spectral hypotheses. -/
theorem exists_power_bound_of_weakRayleighTranslates
    (hY : InfinitesimalBound.IsAdapted Y s) (φ : 𝔘 →ₐ[ℂ] Module.End ℂ V)
    (hop : ∀ i v, D.op i () v = Complex.I • φ (ι𝔤 ((1:ℂ) ⊗ₜ[ℝ] Y i)) v)
    (hnorm : ∀ (c : ℂ) v, ‖D.incl (c • v)‖ = ‖c‖ * ‖D.incl v‖)
    (hφ : ∀ u ∈ R.envelopingCenter, ∃ c : ℂ, ∀ v, φ u v = c • v)
    (hJ : ∀ (c : ℂ) v, ‖J (c • v)‖ = ‖c‖ * ‖J v‖)
    {c : ℝ} (hc : 0 ≤ c) (hs : D.AlmostSymmetric () J c)
    (hi : Function.Injective D.incl) (hd : D.HasEigenExpansion) (hΔ : D.LaplaceSymmetric J)
    (hT : ∀ u, ⟪D.incl (T u), D.incl u⟫ = ‖J u‖ ^ 2)
    (hrange : ∀ a t : ℝ, 0 < a → 0 < t → DenseRange fun u => D.incl (a • D.laplace () u + t • T u))
    (hQ : ∀ B : ℝ, ∃ b : ℝ, 0 < b ∧ ∀ u, ‖D.incl u‖ = 1 →
      (∑ i, ‖D.incl (D.op i () u)‖ ^ 2) ≤ B → b ≤ ‖J u‖ ^ 2)
    (htrans : HasWeakRayleighTranslates Y D J T) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ u,
      ‖D.incl u‖ ≤ C * ‖J (((1 + D.laplace ()) ^ m : Module.End ℝ V) u)‖ := by
  let X := {x : ℝ × V // ‖D.incl x.2‖ = 1 ∧ D.laplace () x.2 = x.1 • x.2}
  let v : X → V := fun x => x.val.2
  let E : X → ℝ := fun x => 1 + x.val.1
  have hE (x : X) : 1 ≤ E x := le_add_of_nonneg_right (D.eigen_nonneg x.property.1 x.property.2)
  have hv (x : X) : D.laplace () (v x) = (E x - 1) • v x := by
    simpa only [E, v, add_sub_cancel_left] using x.property.2
  have hsmall (B : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ x, E x ≤ B → b ≤ ‖J (v x)‖ ^ 2 := by
    obtain ⟨b, hb, h⟩ := hQ B
    refine ⟨b, hb, fun x hx => h _ x.property.1 ?_⟩
    rw [← D.laplace_pairing, hv, map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖D.incl (v x)‖ = 1 from x.property.1, one_pow, mul_one]
    linarith
  have hp : ∃ (m : ℕ) (b : ℝ), 0 < b ∧ ∀ x, b ≤ E x ^ m * ‖J (v x)‖ ^ 2 := by
    apply polynomial_bound_of_translatedRayleighEnergy hY φ hop hnorm hφ hJ hc hs v E hE
      (fun x => x.property.1) hv hsmall
    intro g
    obtain ⟨C, hC⟩ := htrans g
    refine ⟨C, fun e a t ha ht h u => ?_⟩
    obtain ⟨w, y, F, hw, hn, hy, hF⟩ := hC u
    have hl := hd.weighted hΔ hi (a := a) (t := t) (e := e) (fun r z hz hr => h ⟨(r,z), hz, hr⟩)
    have hb := hw.lower (c := 1 - (e + a)) hT ha.le ht.le (hrange a t ha ht) (fun z => by
      linarith [hl z])
    rw [hn, hy] at hb
    linarith [mul_le_mul_of_nonneg_left hF ht.le]
  obtain ⟨m, b, hb, h⟩ := hp
  refine ⟨m, (Real.sqrt b)⁻¹, by positivity, fun u => ?_⟩
  have hpow := hd.power hΔ (b := b) (m := m) (fun r z hz hr => h ⟨(r,z), hz, hr⟩) u
  rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr hb)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
  exact hpow

end Langlands.RealReductive.RealReductiveGroup
