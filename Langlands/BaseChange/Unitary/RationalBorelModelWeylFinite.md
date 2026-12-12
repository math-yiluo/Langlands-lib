# Finiteness of the relative Weyl group of a rational Borel model

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModelWeylFinite`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` of the Borel data `B`, together with a `RationalRootModel` for
`R`, the group `B.W` is finite. Here `B.W` is `Weyl B.borel.M`, the normalizer in \(G\) of the
torus points \(B.\mathrm{borel}.M\) modulo their centralizer.

The parameters `M` and the root model are only hypotheses: the conclusion mentions neither.

## Mathematical background

In a `RationalBorelModel` the group \(G\) is the group of \(k\)-points of a connected
reductive group \(\mathbf G\) over the local field \(k\), and \(B.\mathrm{borel}.M\) is the
group \(\mathbf T(k)\) of \(k\)-points of a maximal torus \(\mathbf T\) contained in a Borel
subgroup defined over \(k\) (the field `torus_eq` of `RationalBorelModel`). Since \(k\) is
infinite, \(\mathbf T(k)\) is Zariski dense in \(\mathbf T\), so its normalizer and
centralizer in \(\mathbf G(k)\) are \(N_{\mathbf G}(\mathbf T)(k)\) and
\(Z_{\mathbf G}(\mathbf T)(k)=\mathbf T(k)\), the latter because a maximal torus of a
connected reductive group is its own centralizer. Hence `B.W` embeds in the absolute Weyl
group \(N_{\mathbf G}(\mathbf T)/\mathbf T\), which is finite by the rigidity of tori: the
identity component of the normalizer of a torus centralizes it.
