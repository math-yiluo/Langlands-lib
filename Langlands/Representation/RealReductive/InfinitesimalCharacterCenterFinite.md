# InfinitesimalCharacterCenterFinite

The module proves that under an action of \(\mathfrak g_{\mathbb C}\) with an
infinitesimal character every vector is finite under the centre
\(Z(\mathfrak g_{\mathbb C})\) of the enveloping algebra.

## Declaration

- `Langlands.RealReductive.isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ hinf v`:
  if an action `dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W` of
  \(\mathfrak g_{\mathbb C}\) on a complex vector space \(W\) has an
  infinitesimal character (`Langlands.Archimedean.HasInfinitesimalCharacter dπ`:
  every \(z\in Z(\mathfrak g_{\mathbb C})\) acts by a scalar), then every
  vector \(v\in W\) is \(Z(\mathfrak g_{\mathbb C})\)-finite
  (`IsEnvelopingCenterFinite R dπ v`: the span of the vectors
  \(d\pi(z)v\), \(z\in Z(\mathfrak g_{\mathbb C})\), is finite-dimensional).

## Proof

For \(z\in Z(\mathfrak g_{\mathbb C})\), the infinitesimal character gives a
scalar \(c\) with \(d\pi(z)=c\cdot\mathrm{id}\), so \(d\pi(z)v=cv\) lies in the
line \(\mathbb C v\). The span of these vectors is therefore a subspace of
\(\mathbb C v\), which is finite-dimensional
(`Submodule.finiteDimensional_of_le`).

## Source

The notion of infinitesimal character is that of Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), §0.2.5, printed p. 4: a module has an
infinitesimal character \(\chi\) when \(\pi(z)=\chi(z)\,\mathrm{Id}\) for all
\(z\in Z(\mathfrak g)\). The \(Z(\mathfrak g)\)-finiteness of every vector is
the immediate consequence proved here.
