import Langlands.Endoscopy.Cover.WeakChevalley
import Langlands.Endoscopy.Cover.PinningCorrection
import Langlands.Endoscopy.TransferFactor.DualTitsTwist

/-! # Adapted simple root parametrizations and the signed endoscopic section -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open GroupScheme Parameter TransferFactor Multiplicative

universe u v w t

/-- At each simple root of the smaller group, the point at parameter one
is a signed point for the same root of the ambient dual group. -/
def IsAdaptedAtOne {I J X X' Y : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
    {n : ℕ} (P : RootPairing I ℤ X Y) (Z : I → ComplexGL n)
    {R : RootPairing J ℤ X' Y} (a : R.Base) (U : a.support → ℂ → ComplexGL n) : Prop :=
  ∀ i : a.support, ∃ k, P.coroot k = R.coroot i ∧ EqOrInv (U i 1) (Z k)

/-- Signed transport by the section of (3.1.1) and the ambiguity of
adapted root parametrizations sharing the same torus. -/
def AdaptedSignsStatement : Prop :=
  ∀ {W Γ : Type u} [Group W] [Group Γ] {n : ℕ} {A : Subgroup (ComplexGL n × W)}
    {I : Type v} [Fintype I] {X : Type w} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing I ℤ X Y} [P.IsReduced] {b : P.Base}
    {ρ : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut P} {q : W →* Γ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}
    (D : DualTits.TwistData A P b ρ δ q j x s) (Z : I → ComplexGL n),
    IsWeakChevalley D.lifts Z →
    let m := fun w => D.lift w * s w
    (∀ w k, EqOrInv (MulAut.conj (m w) (Z k)) (Z ((δ (q w)).indexEquiv k))) ∧
    ∀ {J : Type v} {X' : Type w} [AddCommGroup X'] (R : RootPairing J ℤ X' Y) (a : R.Base)
      (B : Subgroup (ComplexGL n × W)) (π : W →* Equiv.Perm a.support)
      (y : J → Multiplicative ℂ →* ComplexGL n),
      let U := fun (i : a.support) (r : ℂ) => y i (ofAdd r)
      (∀ w (i : a.support), ρ (q w) (R.coroot i) = R.coroot (π w i)) →
      (∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y i)) → IsAdaptedAtOne P Z a U →
      (∀ w i, EqOrInv (m w * U ((π w)⁻¹ i) 1 * (m w)⁻¹) (U i 1)) ∧
      ∀ (Z' : I → ComplexGL n) (y' : J → Multiplicative ℂ →* ComplexGL n),
        IsWeakChevalley D.lifts Z' → (∀ i ∈ a.support, IsDualRootHom B j (R.coroot i) (y' i)) →
        let U' := fun (i : a.support) (r : ℂ) => y' i (ofAdd r)
        (IsAdaptedAtOne P Z' a U' ↔ ∃ d : a.support → ℂˣ,
          (∀ i, d i ^ 2 = 1) ∧ U' = scaleRoots U d)

end Langlands.Endoscopy.Cover
