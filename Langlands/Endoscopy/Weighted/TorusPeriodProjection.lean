import Langlands.Endoscopy.Weighted.TorusLogarithm
import Langlands.Endoscopy.LocalDuality.ExponentialCup

/-! # Projecting integral periods to the cocharacters of a splitting torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal LocalDuality Tate groupCohomology ClassFieldTheory.Local Multiplicative
open scoped _root_.CategoryTheory.MonoidalCategory TensorProduct

namespace TorusLogarithm

variable {G W A B R S : Type} [Group G] [Group W] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {L : TorusComplex W A B} {Y : TorusComplex W R S}
  (p : L.Map Y) (ρ : W →* G) (D : Rep.{0} IntegralScalar.{0} G)

/-- Restriction of logarithms to a lattice on which the action factors through `ρ`.
    The differential vanishes on this lattice and periods restrict integrally. -/
structure PeriodProjection where
  log : B →* Multiplicative (D →+ ℂ)
  equivariant : ∀ w s x, (log (L.act₁ w s)).toAdd x = (log s).toAdd (D.ρ (ρ w)⁻¹ x)
  killed : ∀ a, log (L.d a) = 1
  period : p.f₁.ker → D →ₗ[IntegralScalar.{0}] IntegralScalar.{0}
  integral : ∀ a x, ((period a x).down : ℂ) = (log a.val).toAdd x

namespace PeriodProjection
variable {p ρ D} (P : PeriodProjection p ρ D) {y : (W → R) × S}
  (t : TorusLogarithm p y) (hy : Y.IsCycle y)

theorem period_eq (w : W) (x : D) :
    ((P.period (t.b hy w) x).down : ℂ) =
      (P.log t.s).toAdd (D.ρ (ρ w)⁻¹ x) - (P.log t.s).toAdd x := by
  rw [P.integral, b, map_div P.log, map_div P.log, P.killed, div_one]
  change (P.log (L.act₁ w t.s)).toAdd x - (P.log t.s).toAdd x = _
  rw [P.equivariant]

/-- When `ρ` is onto, the projected period is inflated from the exponential
    boundary of the projected dual point. -/
theorem exists_boundary (hρ : Function.Surjective ρ) (κ : fixedDual (integralAction D))
    (hexp : ∀ x, periodExp ((P.log t.s).toAdd x) = (κ.val (ofAdd x) : ℂ)) :
    ∃ c, IsExponentialBoundary D κ c ∧ ∀ w, c (ρ w) = P.period (t.b hy w) := by
  choose lift hl using hρ
  let c (g : G) := P.period (t.b hy (lift g))
  have hc (g : G) (x : D) : ((c g x).down : ℂ) =
      (P.log t.s).toAdd (D.ρ g⁻¹ x) - (P.log t.s).toAdd x := by
    unfold c
    rw [P.period_eq, hl]
  refine ⟨c, ⟨?_, (P.log t.s).toAdd, hexp, hc⟩, ?_⟩
  · intro g h x
    apply ULift.ext
    change (c (g * h) x).down = (c g x).down + (c h (D.ρ g⁻¹ x)).down
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, hc, hc, hc, mul_inv_rev, map_mul, Module.End.mul_apply]
    abel
  · intro w
    apply LinearMap.ext
    intro x
    apply ULift.ext
    apply Int.cast_injective (α := ℂ)
    rw [hc, P.period_eq]

end PeriodProjection

section Cup
variable {Λ H : Type} [CommRing Λ] [Group H] (M N : Rep.{0} Λ H)
  (c : H → N →ₗ[Λ] Λ) (hc : IsDualCocycle N c)

include hc in
private theorem contract_product (g h : H) (u : M ⊗[Λ] N) :
    contractRight M N (c (g * h)) ((M ⊗ N).ρ g u) =
      contractRight M N (c g) ((M ⊗ N).ρ g u) + M.ρ g (contractRight M N (c h) u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a x =>
    change c (g * h) (N.ρ g x) • M.ρ g a =
      c g (N.ρ g x) • M.ρ g a + M.ρ g (c h x • a)
    rw [hc, N.ρ.inv_self_apply, add_smul, map_smul]
  | add s t hs ht =>
    simp only [map_add, hs, ht]
    abel

include hc in
/-- The evaluation cup has the dual cocycle in the first variable. -/
theorem evaluation_cycle (z : cocycles₁ (M ⊗ N)) : evaluationCup M N c z.val ∈ cocycles₂ M := by
  apply (mem_cocycles₂_def _).mpr
  intro g h k
  change M.ρ g (contractRight M N (c h) ((M ⊗ N).ρ h (z.val k))) -
    contractRight M N (c (g * h)) ((M ⊗ N).ρ (g * h) (z.val k)) +
    contractRight M N (c g) ((M ⊗ N).ρ g (z.val (h * k))) -
    contractRight M N (c g) ((M ⊗ N).ρ g (z.val h)) = 0
  rw [map_mul, Module.End.mul_apply, contract_product M N c hc,
    (mem_cocycles₁_iff _).mp z.property, map_add, map_add]
  abel

end Cup
end TorusLogarithm
end Langlands.Endoscopy.Weighted
