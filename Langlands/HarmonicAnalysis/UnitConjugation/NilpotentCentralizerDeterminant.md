# Determinant of conjugation on an associative centralizer

Let `A` be a finite-dimensional semisimple algebra over a field `F` of characteristic
zero. Suppose `u ∈ Aˣ` satisfies `u N u⁻¹ = t² • N` for `t ∈ Fˣ`. Conjugation by `u`
preserves `C = Subalgebra.centralizer F {N}`. The theorem
`det_conjugationCentralizer_sq` identifies the square of its determinant on `C` with
`(t ^ (finrank F A - finrank F C)) ^ 2` in `Fˣ`. The hypothesis on `u` suffices for
this determinant calculation for any `N`.

The proof uses the invariant pairing `B₀(X,Y) = Tr_F(L_{XY})` of `TraceFormPairing`,
where `L_a` is left multiplication by `a` on `A`. Cyclicity of the trace gives

```text
B₀(NX − XN, Y) = B₀(N, XY − YX).
```

Nondegeneracy of `B₀` identifies the left radical with `C`, and skew-symmetry gives
the same right radical. The form therefore descends to a nondegenerate form `B`
on the vector space `A ⧸ C`. For the induced conjugation equivalence `eQ`,
invariance of `B₀` gives `t² B(eQ x, eQ y) = B(x,y)`. The proof passes to the
linear isomorphism from `A ⧸ C` to its dual defined by `B` and takes determinants.
Writing `d = finrank F (A ⧸ C)`, this gives `(t²)^d det(eQ)^2 = 1`. Conjugation on
`A` has determinant of square one by invariance of `B₀`, and its determinant is the
product of the determinants on `C` and `A ⧸ C`. Combining these identities gives
`det(Ad(u)|C)^2 = (t^d)^2`.

The result is the modulus computation in the proof of Lemma 3.2 of Harish-Chandra,
*Admissible invariant distributions on reductive p-adic groups* (1999), printed
pp. 18–19 (PDF pp. 33–34). Harish-Chandra computes `|det(Ad γ)|` on the
centralizer from the weights of a Jacobson–Morozov triple; the proof here uses
instead the alternating form `(X, Y) ↦ B₀(N, XY − YX)` on the orbit tangent
quotient `A ⧸ C`. That form is the Kirillov form `ω_λ(X, Y) = λ([X, Y])` of
Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (2005),
§17.3, printed pp. 460–461 (PDF pp. 472–473), with `λ = B₀(N, ·)`; it gives the
orbit volume form behind Kottwitz's Lemma 17.2, printed p. 461.
