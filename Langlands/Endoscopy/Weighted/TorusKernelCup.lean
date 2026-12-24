import Langlands.Endoscopy.Weighted.TorusPeriodProjection
import Langlands.Endoscopy.Weighted.TorusLogNaturality
import Langlands.Endoscopy.Weighted.TorusPairingCharacter

/-! # The logarithmic cup on a kernel torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusLogCup
open Principal LocalDuality Tate groupCohomology ClassFieldTheory.Local Multiplicative
open WeylCup StableOrbit TwistedConjugacy TorusLogarithm
open scoped _root_.CategoryTheory.MonoidalCategory TensorProduct

variable {Γ W G N : Type} [Group Γ] [TopologicalSpace Γ] [Group W] [Group G]
  [CommGroup N] [MulDistribMulAction W N]
  {U V A B R S Z : Type} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] [CommGroup Z] [MulDistribMulAction Γ Z]
  {C : TorusComplex Γ U V} {Y : TorusComplex W R S} {L : TorusComplex W A B}
  {p : L.Map (restrict (MonoidHom.id W) Y)} {π : W →* Γ} {ρ : W →* G}
  {M D : Rep.{0} IntegralScalar.{0} G}

/-- Compatibility of evaluation on a pure tensor with restriction of periods. -/
structure KernelEvaluation (E : TorusLogCup (restrict π C) p N) (j : KernelTorusMap Z C)
    (P : PeriodProjection p ρ D) (u : M →+ Additive N)
    (a : (M ⊗[IntegralScalar.{0}] D) →+ Additive Z) : Prop where
  pure : ∀ l (v : M) (x : D), E.left l (j.incl (a (v ⊗ₜ[IntegralScalar.{0}] x)).toMul) =
    (u (Tate.contractRight M D (P.period l) (v ⊗ₜ[IntegralScalar.{0}] x))).toMul

namespace KernelEvaluation
variable {E : TorusLogCup (restrict π C) p N} {j : KernelTorusMap Z C}
  {P : PeriodProjection p ρ D} {u : M →+ Additive N} {a : (M ⊗[IntegralScalar.{0}] D) →+ Additive Z}
  (H : KernelEvaluation E j P u a)

include H in
theorem contract (l : p.f₁.ker) (x : M ⊗[IntegralScalar.{0}] D) :
    E.left l (j.incl (a x).toMul) = (u (contractRight M D (P.period l) x)).toMul := by
  induction x using TensorProduct.inductionOn with
  | tmul v x => exact H.pure l v x
  | add s t hs ht =>
    rw [map_add a, show (a s + a t).toMul = (a s).toMul * (a t).toMul from rfl,
      map_mul, map_mul, hs, ht, map_add (Tate.contractRight M D _), map_add u]
    rfl

variable {y : (W → R) × S} (hy : Y.IsCycle y)
  (t : TorusLogarithm p (pull (MonoidHom.id W) y))
  {b : G → D →ₗ[IntegralScalar.{0}] IntegralScalar.{0}}
  (hb : ∀ w, b (ρ w) = P.period (t.b (cycle (MonoidHom.id W) hy) w))
  (z : cocycles₁ (M ⊗ D)) (c : Cocycle Γ Z) (hc : ∀ w, c.val (π w) = (a (z.val (ρ w))).toMul)

include H hb hc in
/-- On a class from the kernel torus, the second component is one. The
    remaining cup is the inflation of the finite evaluation cup. -/
theorem cup (w v : W) :
    (E.boundary t (cycle (MonoidHom.id W) hy)).cup (pull π (j.push c)) (w, v) =
      (u (evaluationCup M D b z.val (ρ w, ρ v))).toMul := by
  let l := t.b (cycle (MonoidHom.id W) hy) w
  have he : (M ⊗ D).ρ (ρ w) (z.val (ρ v)) = z.val (ρ (w * v)) - z.val (ρ w) := by
    rw [map_mul, (mem_cocycles₁_iff _).mp z.property, add_sub_cancel_right]
  have ha : (a ((M ⊗ D).ρ (ρ w) (z.val (ρ v)))).toMul = π w • c.val (π v) := by
    have div (s t : Additive Z) : (s - t).toMul = s.toMul / t.toMul := rfl
    rw [he, map_sub a, div, ← hc, ← hc, map_mul π, c.property,
      mul_div_cancel_left]
  rw [TorusCupBoundary.cup]
  change E.left l (C.act₀ (π w) (j.incl (c.val (π v)))) *
    (E.boundary t (cycle (MonoidHom.id W) hy)).c w v 1 =
    (u (Tate.contractRight M D (b (ρ w))
      ((M ⊗ D : Rep.{0} IntegralScalar.{0} G).ρ (ρ w) (z.val (ρ v))))).toMul
  rw [map_one, mul_one, ← j.equivariant, ← ha, H.contract, hb]

end KernelEvaluation

/-- Normalization of a character of second cohomology on all inflated
    cocycles of the coefficient representation. -/
structure InflationInvariant (ρ : W →* G) (u : M →+ Additive N)
    (inv : H2 M →+ RationalModIntegers)
    (ι : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ) : Prop where
  phase : ∀ (d : cocycles₂ M) (v : W × W → N) (hv : IsMulCocycle₂ v),
    (∀ w w', v (w, w') = (u (d.val (ρ w, ρ w'))).toMul) →
      HasPhase (inv (H2π M d)) (ι (H2π _ (cocyclesOfIsMulCocycle₂ hv))).toMul

namespace KernelEvaluation
variable {E : TorusLogCup (restrict π C) p N} {j : KernelTorusMap Z C}
  {P : PeriodProjection p ρ D} {u : M →+ Additive N} {a : (M ⊗[IntegralScalar.{0}] D) →+ Additive Z}
  (H : KernelEvaluation E j P u a) {inv : H2 M →+ RationalModIntegers}
  {ι : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ}

include H in
/-- The character of a tensor class is given by the local exponential cup. -/
theorem hasCupValue (I : InflationInvariant ρ u inv ι) (hρ : Function.Surjective ρ)
    (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    {y : (W → R) × S} (hy : Y.IsCycle y) (κ : fixedDual (integralAction D))
    (hexp : ∀ s, p.f₁ s = y.2 → ∀ x, periodExp ((P.log s).toAdd x) = (κ.val (ofAdd x) : ℂ))
    (z : cocycles₁ (M ⊗ D)) (c : Cocycle Γ Z) (hl : IsLocallyConstant c.val)
    (hc : ∀ w, c.val (π w) = (a (z.val (ρ w))).toMul) :
    ∃ b, IsExponentialBoundary D κ b ∧ HasCupValue M D inv b z
      (j.character (onCycles π (E.pairing h₀ h₁ ι)) hy (lcClass c hl)) := by
  let t := lift h₀ h₁ (pull (MonoidHom.id W) y)
  have h := cycle (MonoidHom.id W) hy
  obtain ⟨b, hb, he⟩ := P.exists_boundary t h hρ κ (hexp t.s t.exp_s)
  let d : cocycles₂ M := ⟨evaluationCup M D b z.val, evaluation_cycle M D b hb.1 z⟩
  refine ⟨b, hb, d, rfl, ?_⟩
  rw [j.character_class]
  change HasPhase _ (E.pair h₀ h₁ ι (pull π (j.push c)) (pull (MonoidHom.id W) y))
  rw [E.pair_eq h₀ h₁ ι t (cycle π (j.cycle c hl)) h]
  exact I.phase d _ ((E.boundary t h).cup_cycle (cycle π (j.cycle c hl)))
    (H.cup hy t he z c hc)

end KernelEvaluation
end Langlands.Endoscopy.Weighted.TorusLogCup
