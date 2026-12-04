# Every positive Riemann form on complex periods comes from an ample line bundle

`ComplexRiemannFormRealizationStatement` asserts the following. Let `A` be an
abelian scheme over `Spec ℂ` with its actual exponential `u`, and let `W` be a
presentation of its actual dual. Every positive Riemann form `R` on the period
lattice `u.periodLattice` then computes the finite Weil values of
`lineBundleMumford P A W L` for some ample line bundle `L` on `A`, with sign
`1` or `-1` in `IsComplexWeilForm`. Explicitly, for one of the two signs `ε`,
the Weil pairing of `exp(x / n)` with `φ_L(exp(y / n))` equals
`exp(2πi ε / n) ^ R(x, y)` for all periods `x, y` and positive `n`.
`ComplexRiemannForm` uses the convention `R(x, i x) > 0` for `x ≠ 0`.

Only the existence of `L` is asserted, for one of the two signs. The sign may
depend on the data; `ComplexAmpleWeilFormStatement` is the companion statement
with one sign for all ample bundles.

## Source

D. Mumford, *Abelian Varieties* (Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`:

- §2, the Appell–Humbert theorem, printed p. 20 (PDF p. 15). Every Hermitian
  form `H` on `V` with `E = Im H` integral on the lattice `U` gives a line bundle
  `L(H, α)` on `V / U`. The Lemma on p. 20 gives a suitable `α` for any such `H`.
  A positive Riemann form `R` in the convention of `ComplexRiemannForm` gives
  such an `H` with `E = −R`.
- §3, Theorem of Lefschetz, printed pp. 29–30 (PDF pp. 19–20): if `H` is
  positive definite, sections of `L(H, α)^{⊗3}` embed `V / U` in projective
  space. Since `A` is projective, the comparison of analytic and algebraic line
  bundles (GAGA) gives an algebraic line bundle corresponding to `L(H, α)`, and
  this bundle is ample.
- §24, Theorem 1 and the computation after it, printed p. 237 (PDF p. 123):
  `ē_n(π(u/n), φ_L π(v/n)) = (e^{2πi/n})^{−E(u, v)}` for periods `u, v`.

J. S. Milne, *Abelian Varieties* (1986, author revision 2022), §16,
Example 16.3, printed pp. 30–31 (literature ID
`milne-abelian-varieties-1986-author-2022`), summarizes the same comparison:
`NS(A)` is the kernel of `H^2(A^an, ℤ) → H^2(A^an, 𝒪)`, an ample class gives a
nondegenerate Riemann form, and the Weil pairing is the exponentiated form with a
minus sign. The statement is derived from these sources and identifies the
period lattice with the kernel of the actual exponential `u`.
