# Local integrability of the inverse square root of the Weyl discriminant

`generalLinearInverseDiscriminantLocalIntegrability` proves local integrability
of `|D(g)|^(-1/2)` for every Borel Haar measure on `GL_n(F)`, where `F` is a
characteristic-zero nonarchimedean local field and `|·|` is the
residue-normalized absolute value. The inverse has value zero at zeros of
the discriminant.

The commutator Lie algebra of `n` by `n` matrices has rank `n`. The proof
extends scalars to an algebraic closure, views the resulting algebra as a
one-factor product of split matrix algebras, and applies the rank formula.
Consequently the group-to-Lie discriminant comparison identifies
`adjointEta F g.val` with `D(g) det(g)^(n-1)` on regular semisimple units.

The additive local integrability of `|adjointEta|^(-1/2)` follows by applying
`locallyIntegrable_cartanLogMajorant_of_normalizedBound` at logarithmic
exponent zero. In unit coordinates a locally constant positive density
converts the additive measure to group Haar measure up to a constant.
On each compact set the density and `sqrt(|det(g)|^(n-1))` are bounded.
Multiplying by these factors transfers the additive estimate to the group
estimate, since the regular semisimple locus has full Haar measure.

The comparison uses the group discriminant from Laurent Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), printed p. 105 (PDF p. 116), and the Lie discriminant from
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups* (1999), Introduction, printed p. 2 (PDF p. 17).
