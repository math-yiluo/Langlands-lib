# The normalized exceptional constant term for compact-finite sections

`KPExceptionalConstantTermHolomorphyKFiniteStatement` states a holomorphic extension
property for the Hilbert-symbol cover of \(GL_r(\mathbb A_K)\) with its rational
splitting. It retains the number field, compactness of \(\mathbb A_K/K\), positive
covering degree \(n\), primitive root, local data and topologies, and injective
character of \(\mu_n(K)\) of `KPExceptionalConstantTermHolomorphyStatement`.
This module states the property without proving it.

## Sections and continuation

`KPExceptionalConstantTermHolomorphyKFiniteProperties` formulates the property for
cocycle data `D`, parameter `c`, rational lift `σ` and character `ε`. Fix a genuine
exceptional quasicharacter \(\omega\) with real exponent \(l\), its positive-root
Hecke characters \(\chi_{ij}\), and their completed L-functions \(\Lambda_{ij}\).
Write \(S\) for those sections in `kpEisensteinSections` for \(\omega\) whose right
translates under the preimage of `kpArchimedeanCompact K r` by `kpCoverProjection D`
span a finite-dimensional complex vector space (`IsInfiniteSubgroupFinite`).

The arguments of `Eis` are a parameter \(\nu\in\mathbb C^r\) and a complex-valued
function on the cover. The two conditions on `Eis` use only sections in \(S\).

* When \(l+\operatorname{Re}\nu\) satisfies `IsKPEisensteinDominant`, for every
  \(f\in S\) and every flat Borel family \(F\) through \(f\), `Eis ν f` equals the
  Eisenstein series of \(F(\nu)\).
* For all \(f\in S\) and all points \(g\) of the cover, the scalar function
  \(\nu\mapsto\mathrm{Eis}(\nu,f)(g)\) satisfies `IsMeromorphicOn` with the same
  regular domain \(U\). This includes local meromorphic presentations throughout
  parameter space and holomorphy on the open dense set \(U\).

## Extension

Suppose \(C\) is analytic at zero and, near zero, satisfies
\[
 C(\nu)=\left(\prod_{i<j}\Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\right)^{-1}
\]
wherever each factor is analytic at its indicated argument. For every \(f\in S\)
there is a neighbourhood \(W\) of zero common to all \(g\). For each \(g\) there
is a function \(H\) complex differentiable on \(W\) with
\[
 C(\nu)\,\operatorname{CT}_B(\mathrm{Eis}(\nu,f))(g)=H(\nu)
 \qquad(\nu\in W\cap U).
\]
Here \(\operatorname{CT}_B\) is `borelConstantTerm` for the unipotent lifts in
`kpNumberFieldUnipotentLiftFamily`.

## Origin

Kazhdan and Patterson, *Metaplectic forms*, §II.1, Proposition II.1.2 (p. 110),
express the Borel constant term in the convergence region as a sum of intertwining
integrals. Their exceptional residue computation (pp. 113–114) supplies the
positive-root normalization. The extension on a common neighbourhood is a derived
formulation motivated by this computation. The choice of \(S\) follows the
compact-finite continuation clause in `KPCoverEisensteinInstance`. Restricting the
premises along with the conclusion matters because the continuation data supplied
on \(S\) need give no information about `Eis` on the other sections.
