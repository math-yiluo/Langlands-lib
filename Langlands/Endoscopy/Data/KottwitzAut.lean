import Langlands.Endoscopy.Data.Out

/-! # Kottwitz's automorphisms of an endoscopic datum

Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §7.1–7.2, defines an
endoscopic datum for `G` as a pair `(s, ρ)` with `s ∈ Ĝ/Z(Ĝ)` semisimple and
`ρ : Γ → Out(Ĥ)`, `Ĥ = Cent(s, Ĝ)°`. An isomorphism `(s, ρ) → (s, ρ)` is an element `g ∈ Ĝ` with
`Int(g) Ĥ = Ĥ` (7.2.1), `ρ = Int(g) ∘ ρ ∘ Int(g)⁻¹` in `Out(Ĥ)` (7.2.2), and such that
`Int(g) s` and `s` have the same image in `π₀([Z(Ĥ)/Z(Ĝ)]^Γ)` (7.2.3). The number `λ` of
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9, is the order of
`Aut(s, ρ)/Ĥ` (Kottwitz 1984, 8.1 and (7.6.1)).

This file writes these conditions for a standard endoscopic datum of the matrix model and
states that for elliptic data they define the group `EndoscopicDatum.aut`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open scoped Pointwise

universe u

/-- The action of `W` on `Ĝ` factors through a finite quotient: the elements of the L-group lying
over a subgroup of finite index of `W` act on `Ĝ` by inner automorphisms of `Ĝ`. This holds for the
L-group `Ĝ ⋊ W_F` whose action factors through `Gal(E/F)` for a finite extension `E/F`. -/
def _root_.Langlands.Endoscopy.Generic.MatrixLGroup.HasFiniteAction {W : Type u} [Group W]
    (L : MatrixLGroup W) : Prop :=
  ∃ N : Subgroup W, N.FiniteIndex ∧ ∀ x ∈ L.group, x.2 ∈ N →
    ∃ g ∈ L.dual, ∀ y ∈ L.dual, x.1 * y * x.1⁻¹ = g * y * g⁻¹

namespace EndoscopicDatum

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- The centre `Z(Ĝ')` of the dual group `Ĝ'` of the datum. -/
def dualCenter : Subgroup (ComplexGL L.n) :=
  D.dual ⊓ Subgroup.centralizer (D.dual : Set (ComplexGL L.n))

/-- The preimage in `Z(Ĝ')` of `[Z(Ĝ')/Z(Ĝ)]^Γ`: the elements `z ∈ Z(Ĝ')` such that for every
element `x` of `𝒢'` the commutator `x z x⁻¹ z⁻¹` lies in `Z(Ĝ)`. The action of `w ∈ W` is
conjugation by any element of `𝒢'` over `w`. -/
def centerFixed : Subgroup (ComplexGL L.n) where
  carrier := {z | z ∈ D.dualCenter ∧
    ∀ x ∈ D.group, x.1 * z * x.1⁻¹ * z⁻¹ ∈ center L.toMatrixLGroup}
  one_mem' := ⟨D.dualCenter.one_mem, fun _ _ => by simp⟩
  mul_mem' := by
    rintro z w ⟨hz, hzx⟩ ⟨hw, hwx⟩
    refine ⟨D.dualCenter.mul_mem hz hw, fun x hx => ?_⟩
    have hzL : z ∈ L.dual := D.dual_le hz.1
    have hc := hwx x hx
    have hcomm : z * (x.1 * w * x.1⁻¹ * w⁻¹) = (x.1 * w * x.1⁻¹ * w⁻¹) * z :=
      Subgroup.mem_centralizer_iff.mp hc.2 z hzL
    have key : x.1 * (z * w) * x.1⁻¹ * (z * w)⁻¹ =
        (x.1 * z * x.1⁻¹ * z⁻¹) * (x.1 * w * x.1⁻¹ * w⁻¹) := by
      calc x.1 * (z * w) * x.1⁻¹ * (z * w)⁻¹
          = (x.1 * z * x.1⁻¹ * z⁻¹) * (z * (x.1 * w * x.1⁻¹ * w⁻¹)) * z⁻¹ := by group
        _ = (x.1 * z * x.1⁻¹ * z⁻¹) * ((x.1 * w * x.1⁻¹ * w⁻¹) * z) * z⁻¹ := by rw [hcomm]
        _ = (x.1 * z * x.1⁻¹ * z⁻¹) * (x.1 * w * x.1⁻¹ * w⁻¹) := by group
    rw [key]
    exact (center L.toMatrixLGroup).mul_mem (hzx x hx) hc
  inv_mem' := by
    rintro z ⟨hz, hzx⟩
    refine ⟨D.dualCenter.inv_mem hz, fun x hx => ?_⟩
    have hzL : z ∈ L.dual := D.dual_le hz.1
    have hc := hzx x hx
    have hcomm : z⁻¹ * (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ = (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ * z⁻¹ :=
      Subgroup.mem_centralizer_iff.mp ((center L.toMatrixLGroup).inv_mem hc).2 z⁻¹
        (L.dual.inv_mem hzL)
    have key : x.1 * z⁻¹ * x.1⁻¹ * z⁻¹⁻¹ = (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ := by
      calc x.1 * z⁻¹ * x.1⁻¹ * z⁻¹⁻¹ = z⁻¹ * (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ * z := by group
        _ = (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ * z⁻¹ * z := by rw [hcomm]
        _ = (x.1 * z * x.1⁻¹ * z⁻¹)⁻¹ := by group
    rw [key]
    exact (center L.toMatrixLGroup).inv_mem hc

/-- The group `[Z(Ĝ')/Z(Ĝ)]^Γ`, as the quotient of `D.centerFixed` by its intersection with
`Z(Ĝ)`, with the quotient topology. -/
abbrev CenterQuotient : Type :=
  D.centerFixed ⧸ (center L.toMatrixLGroup).subgroupOf D.centerFixed

/-- The image in `π₀([Z(Ĝ')/Z(Ĝ)]^Γ)` of an element of `D.centerFixed`. -/
def componentClass (z : D.centerFixed) : ConnectedComponents D.CenterQuotient :=
  ConnectedComponents.mk (QuotientGroup.mk z : D.CenterQuotient)

/-- Kottwitz (1984) (7.2.1)–(7.2.3) for an element `g` and the datum itself: `g ∈ Ĝ`,
`g Ĝ' g⁻¹ = Ĝ'`; for every `x ∈ 𝒢'` the automorphisms of `Ĝ'` given by conjugation by
`g x g⁻¹` and by `x` agree modulo an inner automorphism of `Ĝ'`, so `Int(g)` fixes the
homomorphism `ρ : W → Out(Ĝ')` defined by `𝒢'`; and `g s g⁻¹` and `s` lie in `D.centerFixed`
and have the same image in `π₀([Z(Ĝ')/Z(Ĝ)]^Γ)`. -/
def IsKottwitzAut (g : ComplexGL L.n) : Prop :=
  g ∈ L.dual ∧ ConjAct.toConjAct g • D.dual = D.dual ∧
    (∀ x ∈ D.group, ∃ y ∈ D.dual, ∀ z ∈ D.dual,
      (g * x.1 * g⁻¹) * z * (g * x.1 * g⁻¹)⁻¹ = (y * x.1) * z * (y * x.1)⁻¹) ∧
    ∃ (hs : D.s ∈ D.centerFixed) (hgs : g * D.s * g⁻¹ ∈ D.centerFixed),
      D.componentClass ⟨g * D.s * g⁻¹, hgs⟩ = D.componentClass ⟨D.s, hs⟩

end EndoscopicDatum

/-- Kottwitz (1984), §7.3: for elliptic standard data the automorphisms of `(s, ρ)` are the
`g ∈ Ĝ` with `g 𝒢' g⁻¹ = 𝒢'` and `g s g⁻¹ ∈ Z(Ĝ) s`, that is, the group `EndoscopicDatum.aut`.
The matrix model is reductive and its action of `W` on `Ĝ` factors through a finite quotient. -/
def KottwitzAutStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : MatrixLGroup W)
    (D : StandardEndoscopicDatum L), L.IsReductiveModel → L.HasFiniteAction → D.IsElliptic →
    ∀ g : ComplexGL L.n, D.IsKottwitzAut g ↔ g ∈ D.aut

end Langlands.Endoscopy.Data
