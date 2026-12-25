import Langlands.Stabilization.Local.EpsilonCuspidal

/-! # Cancellation of the descent terms on induced distributions -/

noncomputable section
namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted

universe u v w z t e b l

/-- The orbital evaluation at an index whose parameter lies in `U` is a
geometric distribution supported over `U`: it annihilates every test
vanishing near the class of that parameter. -/
private theorem eval_mem_supportedOn {Y : Type z} [TopologicalSpace Y] (A : Tests.{u,w})
    (p : A.Index → Y) {U : Set Y} (i : A.Index) (hi : p i ∈ U) :
    A.eval i ∈ supportedOn A p U := by
  apply (le_iSup (fun c : U => geometricAt A (Endoscopy.Weighted.classFilter p c.val)) ⟨p i, hi⟩)
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨T, hT, h⟩ := Filter.mem_comap.mp hf
  exact h (show i ∈ p ⁻¹' T from (show p i ∈ T from mem_of_mem_nhds hT))

namespace ProperDescent

variable {M R : LeviChart.{u,v,w}} {B : Tests.{u,w}} {Y : Type z}
    [TopologicalSpace Y] {pR : R.Index → Y}
    {I IE : Dist M.orb.compact →ₗ[ℂ] Dist B}
    {A : Type e} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {W : Type b} [Group W] [TopologicalSpace W] {ι κ Λ : Type l} [Fintype ι] [Fintype κ] [Fintype Λ]
    (S : ProperDescent M R B pR I IE A W ι κ Λ)

theorem proper_of_ne_zero (hg : DescentGeometryLaws.{e,b}) (l : Λ)
    (hl : descentD S.aG S.aR S.aM (S.aL l) ≠ 0) : S.aL l ≠ S.aG := by
  intro he
  have hu := ((hg A S.aG S.aR S.aM (S.aL l) S.gm S.strict.le (S.gl l) (S.lr l)).1.mp hl).2
  rw [he, sup_eq_left.mpr S.gm] at hu
  exact S.strict.ne hu

theorem induced (hd : EndoscopicInductionLaws.{u,w,b,l,l,l,e}) (hg : DescentGeometryLaws.{e,b})
    {τ : Dist R.orb.compact} (hτ : τ ∈ supportedOn R.orb.compact pR Set.univ) :
    IE (S.c.dualMap τ) = I (S.c.dualMap τ) := by
  obtain ⟨hm, he⟩ := hd R.orb.compact M.orb.compact B W ι κ Λ S.L S.E S.D S.U S.V
    A S.aG S.aR S.aM S.aL S.c S.f S.j S.c' S.top S.lower S.kerTop S.kerLower
    S.allowed S.transfer S.individual τ (S.span hτ)
  rw [S.computes _ hm, he, S.ordinary τ hτ]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : descentD S.aG S.aR S.aM (S.aL l) = 0
  · simp [hl]
  · rw [S.comparison l (S.proper_of_ne_zero hg l hl) τ hτ]

end ProperDescent

theorem epsilonCuspidal : EpsilonCuspidalStatement.{u,v,w,z,t,e,b,l} := by
  intro hd hg hq M R B Y Y' _ _ p pR Z _ q X V I IE P θ ε hε A _ _ _ W _ _ ι κ Λ _ _ _ S hS ρ hρ C hadj
  have hzero : ∀ τ ∈ supportedOn R.orb.compact pR Set.univ, ∀ f, ρ (S.c.dualMap τ) (ε f) = 0 := by
    intro τ hτ f
    rw [hε.2.2.1 ρ hρ f _ (hS τ hτ), S.induced hd hg hτ, sub_self]
  refine ⟨fun τ hτ => ⟨S.induced hd hg hτ, hzero τ hτ⟩, ?_⟩
  apply LinearMap.ext
  intro f
  apply (hq R.orb.almost).2
  intro i
  change R.orb.almost.eval i (C (ε f)) = R.orb.almost.eval i 0
  rw [hadj, map_zero]
  exact hzero _ (eval_mem_supportedOn R.orb.compact pR i (Set.mem_univ _)) f

end Langlands.Stabilization.Local.Epsilon
