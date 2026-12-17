# Integral models of local tori

`Langlands.Ngo.Nonstandard.torusIntegralModel` proves
[`TorusIntegralModelStatement`](TorusHaar.md). For a torus $T$ over a
nonarchimedean local field $F$, it gives an integral model over the valuation
ring $\mathcal O_F$. This supplies the model used to form congruence subgroups
in the [local isomorphism criterion](ProPIsogeny.md).

The proof uses the embedding and closure steps of the
[maximal bounded subgroup construction](../../GroupScheme/IntegralModel/MaximalBoundedConstruction.md).
By `SplittingAssembly.isAffine_of_isTorus` and `IsTorus.smooth`, the torus is
affine and smooth over $F$, hence its structure morphism is affine and locally
of finite type. Thus `affineLinearEmbeddingStatement` gives a closed embedding
$T\hookrightarrow\mathrm{GL}_{n,F}$. Take `GeneralLinear.standardIntegralModel`
on the coordinate lattice $\mathcal O_F^n$. Since $\mathcal O_F$ is a discrete
valuation ring with fraction field $F$, `integralModelSchematicClosure` gives
the schematic closure in this model, with its generic fibre identified with
$T$. The proof keeps this integral model. It imposes no condition on its
integral points and claims no smoothness of the closure.
