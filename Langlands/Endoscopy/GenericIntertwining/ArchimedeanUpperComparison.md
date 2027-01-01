# Whittaker comparison on one upper Jacquet cell

AGIKMS, arXiv:2410.13504v3, §1.8 defines the two functionals in
Theorem 1.8.1 by continuation from Jacquet integrals. For the complete
linear flag both integrals use the full upper unipotent \(U\). This
module specializes the smooth comparison to those coordinates.

Let \(w_0\) denote the signed longest lift. `FlagPair.upperCell`
has opposite subgroup the lower unipotent, representative \(w_0\),
domain \(U\), and the given Haar measure \(\mu\) on \(U\).
`upperCell_integrand` computes the integrand for an inducing form
\(\ell\) and smooth section \(F\) as
\[
  \ell\bigl(F((w_0^{-1}u)^{-1})\bigr)
    \,\psi\left(\sum_{i+1=j}u_{ij}\right)^{-1}.
\]
In the convention of §1.8 the section is \(f(x)=F(x^{-1})\).
The inverse on the character comes from the Jacquet integral.

For a permutation \(p\), the moved chamber representative is
\(w_0\widetilde p\). The cell construction multiplies on the right by
\(\widetilde p^{-1}\). `cell_at_permutation` cancels the two factors,
proving equality of cells including their measures. Taking the
identity permutation gives the same cell for the source. The proof
transfers both entire families of `PinnedComparison` along these
equalities. Uniqueness of entire continuation then gives
`UpperComparison.equation` for any supplied pair of such families.

`glReal_upperComparison` and `glComplex_upperComparison` apply to an
irreducible unitary representation \(\pi\) of the full diagonal Levi
with ordinary or twisted return as in `FlagPair.Returns`. The
additive scale is a nonzero real number, embedded in the complex
field in the complex case. At the split phase \(t\) of \(\pi\)
there is a unique operator \(A\) satisfying `UpperComparison`.
For every Haar measure on \(U\) and every nonzero continuous inducing
form, the source and transported target have entire Jacquet families,
nonzero at every parameter, with
\[
   \Omega_w(wt)\circ A=\Omega(t).
\]
The target is induced from the Weyl transport of the restriction to
the zero Levi. The return condition concerns the full Levi. Uniqueness
uses the normalization in `PositionedComparison`, which also gives
the comparison in the opposite coordinates at the same scale.
This result uses the detected spectrum of the smooth model. An
identification with a separately constructed parameter normalization
would require a further comparison.
