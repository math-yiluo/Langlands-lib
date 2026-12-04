# The tame character formulas on nearby stalks

`LocalFourierTameNearbyCharacterStatement` restates the six formulas of
Laumon (1987), Proposition (2.5.3.1), printed p. 165, on the degree-one
nearby stalks of `LocalFourierNearby`. It uses the canonical arithmetic
action `localFourierNearbyStalkAction` in place of the action of a chosen
system of vanishing-cycle maps.

Let `k` be finite, `ℓ` a prime different from its characteristic, and
`ψ` a nontrivial additive character. In Laumon's proof the source of the
phase `(0,∞')` is the punctured trait at zero, with source coordinate
`x = t`. The source of the phases `(∞,0')` and `(∞,∞')` is the punctured
trait at infinity, with source coordinate `x = 1/t` (Lemme (2.4.2.1),
printed p. 162). For the trivial line on the source of each phase:

- the `(0,∞')` nearby stalk is equivariantly isomorphic to the generic stalk
  of the trivial line at `∞'`;
- the `(∞,0')` nearby stalk is equivariantly isomorphic to the generic stalk
  of `E(−1)` at `0'`;
- the `(∞,∞')` nearby stalk vanishes.

In Lean all punctured end traits are the spectrum of the same field
`endField k`, with the same uniformizer `t`, and the phase records which
source coordinate `t` stands for. `localFourierInput` takes its lisse sheaf
on `puncturedEnd k .zero`, which is this common punctured trait. The single
complex `C₁`, the input of the trivial line, is therefore the trivial input
of all three phases, at zero for `(0,∞')` and at infinity for the other two.

Fix a primitive `n`-th root of unity in `k` and a nontrivial character `χ`
of `ℤ/n` with values in `PadicAlgCl ℓ`. For the Kummer line of `χ` at zero,
the `(0,∞')` nearby stalk is equivariantly isomorphic to the generic stalk
of `Kχ(t') ⊗ G(χ,ψ)` at `∞'`. For the Kummer line of `χ` at infinity, the
`(∞,0')` nearby stalk is equivariantly isomorphic to the generic stalk of
`Kχ(t') ⊗ G(χ⁻¹,ψ)` at `0'`, and the `(∞,∞')` nearby stalk vanishes. The
target complexes are those of `LocalFourierTameCharacterStatement`.

`LocalFourierTameNearbyReductionStatement` is the implication from
`LocalFourierTameNearbyCharacterStatement` to
`LocalFourierTameCharacterStatement`, in the same universe.

## Nearby and vanishing stalks

For each of the three phases, the open on which the local kernel is defined
misses the pair of closed points. The special stalk of the kernel vanishes
there, and the second arrow of the specialization triangle identifies the
degree-one nearby stalk with the degree-one vanishing stalk, compatibly with
the actions (`LocalFourierNearby`). This identification for all three local
kernels is what allows the canonical nearby action to replace the action of a
chosen system.

Laumon's proof of (2.5.3.1), printed p. 166, uses nearby cycles explicitly
only for the target `∞'`. The proof of Proposition (2.3.3.1), printed
p. 161, identifies `RΨ` with `RΦ` there because the kernel vanishes on the
special fibre over `∞'`. The vanishing of `F^(∞,∞')` for the nontrivial
Kummer character is deduced from Lemme (2.5.3.2), printed p. 167, which is a
statement about nearby cycles.

For the target `0'`, Laumon instead uses the global vanishing-cycle
comparison of Proposition (2.3.2.1), printed p. 160, and Lemme
(2.4.2.1)(ii), printed p. 162. There `F^(∞,0')` is computed by `R⁰Φ` at
`0'` of the global Fourier transform. For the constant input the global
transform is punctual at `0'`: its global nearby cycles there vanish, while
its degree-zero vanishing cycles give the Tate line. The description of the
local transform at `(∞,0')` by nearby cycles of the local kernel is not part
of that argument. It follows from the vanishing of the special stalk of the
local kernel.
