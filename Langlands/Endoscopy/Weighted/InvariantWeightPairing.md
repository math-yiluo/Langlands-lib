# An invariant form pairing opposite cocharacter weight spaces

`Langlands.Endoscopy.Weighted.InvariantWeightPairing` states
`GradedNilpotent.InvariantWeightPairingStatement`. This module gives no proof.

Let `k` be a field and `G` an affine connected reductive group over `k`. Assume
`WaldspurgerGood N (ringChar k)` and that `G` has split rank at most `N` after
base change to an algebraic closure of `k`. Write `𝔤 = Lie(G)(k)`, represented
by `Additive (lieKernel G k)` with the bracket from
`Langlands.GroupScheme.Lie.FieldAlgebraLie`. For a `k`-cocharacter `ν` put
`𝔤(w) = weightSpace ν (Gm.powerHom _ w)` for each integer `w`.

The statement asks for a single `k`-bilinear form `B` on `𝔤` with three properties.

1. `B a b = B b a` for all `a, b`.
2. `B ⁅x, a⁆ b = −B a ⁅x, b⁆` for all `x, a, b`.
3. For every `ν` and every `w ≠ 0`, if `a ∈ 𝔤(w)` and `B a b = 0` for all
   `b ∈ 𝔤(−w)`, then `a = 0`.

The quantifier on `B` precedes the one on `ν`. Applying the last condition to both
`w` and `−w` and using symmetry gives a perfect pairing in finite dimension.
Weight zero is excluded. In particular, the conclusion allows a radical on the
centre as can occur for the Killing form.

## Origin and use

Jantzen, *Nilpotent Orbits in Representation Theory*, Lemma 5.7, pp. 52–53,
assumes a nondegenerate symmetric `G`-invariant form. Invariance under a cocharacter
makes distinct weights orthogonal unless they sum to zero, and differentiation
gives property 2. For `X ∈ 𝔤(2)` and `i ≥ 1`, the duality argument for
`[𝔤(i), X] = 𝔤(i + 2)` uses only the pairings in weights `±i` and `±(i + 2)`.
In fact, a vector in `𝔤(−i − 2)` annihilates the bracket image precisely when
its bracket with `X` annihilates `𝔤(i)`, hence precisely when it centralizes `X`.
This explains the restriction in property 3.

Jantzen discusses Killing and trace forms in the proof of Proposition 5.8,
p. 53, for specific classes of groups. The existence assertion here uses the
rank and characteristic hypotheses of `GradedAssociatedCocharacterStatement`
and applies over arbitrary fields satisfying those bounds. It is a separate
derived problem. One possible approach is to use the Killing form and check,
after scalar extension to an algebraic closure, that it pairs opposite root
spaces nondegenerately. A maximal torus containing the image of `ν` then
decomposes each nonzero weight space into root spaces. Invariance under this
torus forces all other root pairings to vanish, so the desired nondegeneracy
would follow by descent. This approach requires the root pairings to remain
nonzero at the primes allowed by `WaldspurgerGood`.

Source `jantzen-2004-nilpotent-orbits-lie-theory`, Lemma 5.7 and Proposition 5.8,
PDF pp. 63–64, SHA-256
`2b8f3570af54070c176c0eb16cfe6767b613032deb2d3dec0c4f5c8c303c1ff3`.
