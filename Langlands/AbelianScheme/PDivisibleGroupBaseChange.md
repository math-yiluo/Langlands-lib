# Base change of the abelian \(p\)-divisible group

`Langlands.AbelianScheme.pDivisibleGroupBaseChangeIso` identifies
the base change of the \(p\)-divisible group of \(A\) with the
\(p\)-divisible group of the base-changed abelian scheme. The base map is
\(\operatorname{Spec}S\to\operatorname{Spec}R\) for an \(R\)-algebra \(S\).
At level \(n\), the map is `GroupScheme.torsionBaseChangeIso` for
multiplication by \(p^n\). The isomorphisms commute with inclusions by
checking their composites with the inclusions into the ambient abelian
scheme. They therefore give an isomorphism of towers, including the
multiplication transfers, by `PDivisibleGroup.isoOfInclusionDiagrams`.

`pDivisibleGroupBaseChangeNatIso` gives naturality in \(A\) using
`GroupScheme.torsionMap_baseChange` at every level. This comparison on the
group schemes of the kernel tower supplies the base change on towers
used before passing to the Dieudonné module in Waterhouse, *Abelian
varieties over finite fields*, §1.2.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
