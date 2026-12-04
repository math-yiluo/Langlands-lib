# Character shifts and Hermitian adjoints of adelic centre operators

## Statement

`AdelicCenterAdjointMonicStatement`: for central elements \(z_0, \dots, z_{n-1}\) of the centre
\(Z\) of the complexified archimedean enveloping algebra of \(G\) and a complex scalar
\(\kappa\),
\[
\operatorname{adj}\Bigl(\kappa^n \cdot 1 + \sum_{j<n} \kappa^j z_j\Bigr)
= \bar\kappa^n \cdot 1 + \sum_{j<n} \bar\kappa^j \operatorname{adj}(z_j),
\]
where \(\operatorname{adj}\) is `adelicCenterAdjoint`, the restriction to the centre of the
Hermitian adjoint of the complexified enveloping algebra.

The module also proves three identities:

- `centerShift_apply_neg_shift`: for a complex Lie algebra and a complex-linear form \(\chi\)
  vanishing on brackets, the centre shifts by \(\chi\) and \(-\chi\) cancel;
- `adelicCenterAdjoint_mul`: \(\operatorname{adj}(z w) = \operatorname{adj}(w)\operatorname{adj}(z)\);
- `adelicCenterAdjoint_involutive`: \(\operatorname{adj}\) is an involution.

## Proof

The cancellation of shifts is `shift_comp_neg` on the underlying enveloping elements together
with extensionality for the centre subalgebra. Product reversal and the involution property
are `complexifiedEnvelopingAdjoint_mul` and `complexifiedEnvelopingAdjoint_involutive`
compared on underlying values. For the monic identity, compare underlying enveloping values:
the adjoint is additive, preserves finite sums and the unit, and is conjugate linear, so the
leading coefficient stays the unit and each scalar \(\kappa^j\) becomes \(\bar\kappa^j\).

## Source

These identities support a derived archimedean centre-operator argument for the generic
separation of the Levi pairing in Lapid's Proposition 5 (*On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13, 2011). In §6, printed p. 323,
Lapid proves the generic vanishing from the finite-adelic invariance of the regularized
pairing and the non-existence of invariant forms between the two induced representations for
parameters in general position. In §7, printed p. 324, he applies Proposition 5 on the Levi
\(M_Q\). The adjoint of a monic central relation, monic in the conjugate parameter, is what an
adjunction argument needs in place of that invariant-form step.
