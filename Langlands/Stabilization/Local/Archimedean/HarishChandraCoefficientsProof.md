# Rationality and decay of the coefficients of Harish-Chandra's map

`harishChandraCoefficients : HarishChandraCoefficientsStatement` proves
the lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, IX.1.5 (printed p. 989), stated in
`Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficients`.
Let \(\mathfrak h\) be a split Cartan subalgebra of a finite-dimensional
complex Lie algebra \(\mathfrak g\), and let \(\sigma_X = \tau_X \circ
\sigma_0\) run over a twisted torus normalizing \(\mathfrak h\). Then the
coefficients \(a_{k,l}(\sigma_X, V)\) of an element \(V \in U(\mathfrak g)\)
in the expansion through Harish-Chandra's map \(\Gamma_{\sigma_X}\)
satisfy:

- (i) they are rational: some power of the discriminant \(D_\star\)
  times \(a_{k,l}\) is a finite combination of exponentials
  \(e^{\mu(X)}\) of elements \(\mu\) of the root lattice;
- (ii) they decay: along a sequence \(X_j\) going to infinity in a
  positive chamber, with \(V\) commuting with the \(\sigma\)-fixed part
  of \(\mathfrak h\), the coefficients with \(k \ne k_0\) tend to zero.

The statement is the conjunction of
`HarishChandraCoefficientsRationalStatement` and
`HarishChandraCoefficientsLimitStatement`. Both parts are derived from
Harish-Chandra's lemma `HarishChandraMapStatement` (for a regular twist
\(\sigma\), the automorphism \(\sigma\) preserves the root part
\(\mathfrak q\), \(D_\star(\sigma) \ne 0\), and \(\Gamma_\sigma :
\operatorname{Sym}(\mathfrak q) \otimes S(\mathfrak h) \to
U(\mathfrak g)\) is bijective), which `harishChandraMap_isomorphism`
proves:

- part (i) is `harishChandraCoefficientsRational_of_harishChandraMap`, in
  `HarishChandraCoefficientsRational`;
- part (ii) is `harishChandraCoefficientsLimit_of_harishChandraMap`, in
  `HarishChandraCoefficientsLimit`.

The proof of the theorem applies both to `harishChandraMap_isomorphism`.
