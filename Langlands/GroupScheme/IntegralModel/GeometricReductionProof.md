# Reduction of inertia-fixed sections in a smooth ground model

`IntegralModel.geometricReduction` proves `GeometricReductionStatement`.
For a smooth affine group over a nonarchimedean local field \(F\), write
\(K=F^{\mathrm{sep}}\), \(O\) for its spectral valuation ring and \(p\)
for the residue characteristic. Let \(M\) be the given model over \(O\).
Conjugate the generic points of the subgroup \(A\) of its sections by
\(a^{-1}\), using the identification of sections of \(G_K\) with \(G(K)\).
Denote the resulting homomorphism by \(f\).

The hypotheses on inertia and Galois stability allow
`GeometricReduction.exists_containing_model` to place \(f(A)\) inside the
integral points of the scalar extension \(P=N_O\) of a single smooth
model \(N\) over the integers of \(F\). Injectivity of generic evaluation
on \(P\) lifts \(f\) uniquely to a homomorphism \(t\) into the sections
of \(P\). Compose \(t\) with reduction for \(P\) and the injective map
from `GeometricReduction.exists_geometric_map`. The latter lemma gives
the required Frobenius equivariance because the generic values of the
lifted sections correspond to \(f\).

The integer \(p\) vanishes in the residue field of \(O\) by the map from
the residue field of \(F\). Inner conjugation is continuous for the
topology on generic rational points. Apply `IntegralModel.kernel_pow_map`
first to the models \(M,P\) with conjugation by \(a^{-1}\). If \(x\)
reduces to the identity, the reduction of \(t(x)\) is killed by some
\(p^n\), and so is its geometric image. Conversely, if that geometric
image is trivial, injectivity gives trivial reduction of \(t(x)\). Apply
the same lemma to \(P,M\) with conjugation by \(a\). This gives the
second kernel estimate.
