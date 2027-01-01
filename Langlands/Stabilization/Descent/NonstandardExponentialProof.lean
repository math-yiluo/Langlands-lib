import Langlands.Stabilization.Descent.NonstandardExponential

/-! # Independence of the extension and multilinearity after exponential descent -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Filter Function
open scoped Local _root_.Topology

universe u

variable {F : Type} [Field F] [NumberField F] {A : Pinned F} {V : Finset (Place F)}
  {P : Pins V} {U : Ordinary.{u} A V} {C : Chart U P}

private def testAt (X : LieFamily P) :
    MultilinearMap ℂ (fun v => ↥(tests (P v))) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ V ℂ).compLinearMap fun v =>
    (LinearMap.proj (X v)).comp (tests (P v)).subtype

private theorem independent (h : C.GermConditions) (dg : Measures P)
    {f : TestFamily P} {φ ψ : U.input.ordinary.Test}
    (hφ : C.Extends f φ) (hψ : C.Extends f ψ) : C.value dg φ = C.value dg ψ := by
  have hz := h.supported (φ - ψ) (by
    intro X hX
    filter_upwards [hφ X hX, hψ X hX] with Y h₁ h₂ g hg
    rw [map_sub, Pi.sub_apply, h₁ g hg, h₂ g hg, sub_self]
    rfl)
  apply sub_eq_zero.mp
  rw [← map_sub, Chart.value, LinearMap.smul_apply, LinearMap.comp_apply, hz, smul_zero]

private theorem extends_add [DecidableEq V] (f : TestFamily P) (v : V)
    (a b : tests (P v)) {φ ψ : U.input.ordinary.Test}
    (hφ : C.Extends (update f v a) φ) (hψ : C.Extends (update f v b) ψ) :
    C.Extends (update f v (a + b)) (φ + ψ) := by
  intro X hX
  filter_upwards [hφ X hX, hψ X hX] with Y h₁ h₂ g hg
  rw [map_add, Pi.add_apply, h₁ g hg, h₂ g hg]
  exact ((testAt Y).map_update_add f v a b).symm

private theorem extends_smul [DecidableEq V] (f : TestFamily P) (v : V)
    (c : ℂ) (a : tests (P v)) {φ : U.input.ordinary.Test}
    (hφ : C.Extends (update f v a) φ) : C.Extends (update f v (c • a)) (c • φ) := by
  intro X hX
  filter_upwards [hφ X hX] with Y h₁ g hg
  rw [map_smul, Pi.smul_apply, h₁ g hg]
  exact ((testAt Y).map_update_smul f v c a).symm

theorem nonstandardExponential : NonstandardExponentialStatement.{u} := by
  intro F _ _ A V U P C dg h
  choose t ht using h.extend
  let H : MultilinearMap ℂ (fun v => ↥(tests (P v))) ℂ := {
    toFun := fun f => C.value dg (t f)
    map_update_add' := by
      intro _ f v a b
      rw [← map_add]
      exact independent h dg (ht _) (extends_add f v a b (ht _) (ht _))
    map_update_smul' := by
      intro _ f v c a
      rw [← map_smul]
      exact independent h dg (ht _) (extends_smul f v c a (ht _)) }
  refine ⟨H, fun f _ hφ => independent h dg (ht f) hφ, ?_⟩
  intro K hK
  exact MultilinearMap.ext fun f => hK f (t f) (ht f)

end Langlands.Stabilization.Descent.Nonstandard
