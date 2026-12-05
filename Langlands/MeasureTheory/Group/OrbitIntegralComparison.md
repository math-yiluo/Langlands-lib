# Orbit integrals of a unimodular group and integrals on the space

This module compares integrals over a group with integrals over a space on
which the group acts. It is the standard argument behind the uniqueness of
invariant measures on a homogeneous space: write a double integral over
\(H\times X\) in two ways with Tonelli's theorem, and use the invariance of
both measures.

## Setting

- \(H\) is a measurable group (`MeasurableMul₂`, `MeasurableInv`) with an
  s-finite measure \(\mu\) that is both left and right invariant
  (`IsMulLeftInvariant`, `IsMulRightInvariant`). No topology on \(H\) is
  assumed, and \(\mu\) need not be finite on any particular set: the Haar
  measure of a unimodular group is the intended example.
- \(X\) is a measurable space with an s-finite measure \(\nu\).
- `act : H → X → X` is jointly measurable on \(H\times X\), and each map
  \(x\mapsto g\cdot x\) preserves \(\nu\).
- Inverses are needed only almost everywhere: for every \(g\),
  \(g^{-1}\cdot(g\cdot x)=x\) for \(\nu\)-almost every \(x\).
- There is a base point \(x_0\), and the action law is needed only at it:
  \(g\cdot(h\cdot x_0)=(gh)\cdot x_0\).
- A map \(s:X\to H\) (not assumed measurable) satisfies
  \(s(x)\cdot x_0=x\) for \(\nu\)-almost every \(x\).

The weak hypotheses allow a partially defined action, such as fractional
linear maps on a domain extended by a junk value outside it: the action needs
to be a genuine action only on the orbit of \(x_0\) and almost everywhere.

## Statements

`lintegral_orbit_mul_lintegral_eq`: for measurable
\(\Phi,\psi:X\to[0,\infty]\),
\[
  \Bigl(\int_H\Phi(g\cdot x_0)\,d\mu(g)\Bigr)\Bigl(\int_X\psi\,d\nu\Bigr)
  =\Bigl(\int_H\psi(g^{-1}\cdot x_0)\,d\mu(g)\Bigr)\Bigl(\int_X\Phi\,d\nu\Bigr).
\]

`lintegral_orbit_inv_eq`: for a measurable set \(K\subseteq X\) with
\(0<\nu(K)<\infty\) and measurable \(\psi\ge0\),
\[
  \int_H\psi(g^{-1}\cdot x_0)\,d\mu(g)
  =\frac{\mu\{g\in H: g\cdot x_0\in K\}}{\nu(K)}\int_X\psi\,d\nu .
\]
The constant in front does not depend on \(\psi\). It may be infinite: it is
finite exactly when the set of \(g\) with \(g\cdot x_0\in K\) has finite
\(\mu\)-measure. When \(H\) carries a topology for which \(\mu\) is finite on
compact sets (for instance a Haar measure), this holds whenever that set is
compact.

## Proof

For `lintegral_orbit_mul_lintegral_eq`, consider
\(F(g,x)=\psi(x)\,\Phi(g\cdot x)\) on \(H\times X\).

1. For \(\nu\)-almost every \(x=s(x)\cdot x_0\), the action law at \(x_0\)
   gives \(\Phi(g\cdot x)=\Phi((g\,s(x))\cdot x_0)\), and right invariance of
   \(\mu\) (`lintegral_mul_right_eq_self`) gives
   \(\int_H\Phi(g\cdot x)\,d\mu=\int_H\Phi(g\cdot x_0)\,d\mu\). Hence the
   left side equals \(\int_X\int_H F\,d\mu\,d\nu\).
2. Tonelli's theorem (`lintegral_lintegral_swap`) exchanges the order to
   \(\int_H\int_X F\,d\nu\,d\mu\).
3. For fixed \(g\), the substitution \(x\mapsto g^{-1}\cdot x\) is
   legitimate because \(x\mapsto g\cdot x\) preserves \(\nu\), and the
   almost-everywhere inverse law turns
   \(\int_X\psi(x)\Phi(g\cdot x)\,d\nu\) into
   \(\int_X\psi(g^{-1}\cdot x)\Phi(x)\,d\nu\).
4. Tonelli's theorem exchanges the order again.
5. For \(\nu\)-almost every \(x=s(x)\cdot x_0\),
   \(\psi(g^{-1}\cdot x)=\psi((g^{-1}s(x))\cdot x_0)\), and left invariance
   of \(\mu\) (`lintegral_mul_left_eq_self`, applied with the translation
   by \(s(x)\)) gives
   \(\int_H\psi(g^{-1}\cdot x)\,d\mu=\int_H\psi(g^{-1}\cdot x_0)\,d\mu\).
   What remains is the right side.

For `lintegral_orbit_inv_eq`, apply the first statement with \(\Phi\) the
indicator function of \(K\). Then
\(\int_H\Phi(g\cdot x_0)\,d\mu\) is the \(\mu\)-measure of the preimage of
\(K\) under \(g\mapsto g\cdot x_0\), which is measurable because the action
is jointly measurable, and \(\int_X\Phi\,d\nu=\nu(K)\). Dividing by
\(\nu(K)\), which is nonzero and finite, gives the formula.
