# Proof that supercuspidal representations of `GL_n` are real twists of unitarizable ones

`Langlands.AllField.supercuspidalUnitaryTwist` proves
`Langlands.AllField.SupercuspidalUnitaryTwistStatement.{u,r}`.

## Route

Fix `F`, `T : LocalFieldData F` with its topology, `n > 0` and an irreducible supercuspidal
`ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n F)`.

1. View `F` as the local-field package `Langlands.AllFieldBZ.LocalFieldPackage.ofField F`,
   whose carrier is `F`, and `T` as its `TopologicalData` (an abbreviation for
   `LocalFieldData` of the carrier). Bundle `ρ` with its two hypotheses as an object `A` of
   `GeneralLinear.SupercuspidalRep`.
2. The object-level theorem `Langlands.AllFieldBZ.supercuspidalRepRealUnitarization` gives a
   real `t` such that the supercuspidal object
   `B = GeneralLinear.SupercuspidalRep.twist (T.determinantPowerCharacter n t) _ _ A` is
   unitarizable. As an object of `SupercuspidalRep`, `B` is again irreducible and
   supercuspidal (`B.property`), and its underlying smooth representation acts on the carrier
   of `ρ` by `g ↦ |det g|_F^t • ρ g`.
3. Take `ρ₀ = B.obj`, `s = -t` and `e` the identity of the common carrier. For every `g` and
   `v`, `|det g|_F^(-t) • |det g|_F^t • ρ g v = ρ g v`, because `|det g|_F` is a positive real
   number and `Real.rpow_add` gives `x^(-t) * x^t = x^0 = 1`.

The package's `TopologicalData` is `LocalFieldData` of its carrier, so `T` serves as both,
and `T.determinantPowerCharacter n t` is `realPowerCharacter (T.determinantNorm n) t`, whose
value at `g` is `|det g|_F^t`. The scalar of step 2 is therefore the scalar of the statement
by definition, which the Lean proof uses through `change`. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
