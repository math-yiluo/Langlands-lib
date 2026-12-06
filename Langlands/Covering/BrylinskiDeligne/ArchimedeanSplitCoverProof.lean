import Langlands.Covering.BrylinskiDeligne.SymbolSplitCoverTopology

/-! # The cover topology over `ℝ` and `ℂ`

This file proves `ArchimedeanSplitCover.ArchimedeanCoverTopologyStatement`: for `F = ℝ` or `ℂ`,
a finite commutative group `A` with the discrete topology and a Steinberg symbol `s` on `F^×` with
values in `A`, the push-out along `s` of a cover of `G(F)` by `K₂(F)` carries exactly one cover
topology.

Let `n` be the cardinality of `A`. Every element of `A` has order dividing `n`, the integer `n` is
invertible in `F` (characteristic zero), and the `n`-th powers form an open subgroup of `F^×`
(`ArchimedeanCoverPowers.isOpen_range_powMonoidHom`, by the inverse function theorem). So `s`
with the exponent `n` is an `ExponentSymbol F A n`, and
`SymbolSplitCover.existsUnique_isCoverTopology` applies. The continuity hypothesis on `s` is not
used: it is a consequence of these facts, since `s` is constant on the cosets of the open subgroup
of `n`-th powers in each variable.

* `archimedeanCoverTopology`: the proof of the statement.
-/

noncomputable section

universe u v w

open Langlands.KTheory

namespace Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover

set_option autoImplicit false

/-- Over `ℝ` or `ℂ`, a Steinberg symbol with values in a finite group `A` is an
`ExponentSymbol F A (Nat.card A)`. -/
def exponentSymbolOfFinite {F : Type u} [RCLike F] {A : Type w} [CommGroup A] [Finite A]
    (s : SteinbergSymbol F A) : ExponentSymbol F A (Nat.card A) where
  symbol := s
  pow_eq_one _ := pow_card_eq_one'
  natCast_ne_zero := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  isOpen_range_pow :=
    ArchimedeanCoverPowers.isOpen_range_powMonoidHom (Nat.cast_ne_zero.2 Nat.card_pos.ne')

/-- **The cover topology over `ℝ` and `ℂ` exists and is unique.** -/
theorem archimedeanCoverTopology : ArchimedeanCoverTopologyStatement.{u, v, w} := by
  intro F _ A _ _ _ _ s _ G D C _ _ p d π h q CD M Q δ E _ S
  exact SymbolSplitCover.existsUnique_isCoverTopology (exponentSymbolOfFinite s) S

end Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover
