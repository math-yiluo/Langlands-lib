# Extension of scalars for ordinary cohomology on compact Hausdorff spaces

Let `K → L` be a field extension and `X` a compact Hausdorff space. `res X K L` is restriction
of scalars from sheaves of `L`-modules to sheaves of `K`-modules (`RestrictScalarsSheaf`).

`nonempty_baseChange_linearEquiv` takes a sheaf `F_K` of `K`-modules, a sheaf `F_L` of
`L`-modules, a morphism `φ : F_K ⟶ res F_L`, a basis `b` of `L` over `K` indexed by `B`, and an
isomorphism `e` from the sheaf of locally finite `B`-families of sections of `F_K`
(`LocallyFiniteSum.sheaf B F_K`) to `res F_L` which on the family supported at `i` is
`b i • φ` (hypothesis `he`, with `smulEnd F_L (b i)` the multiplication by `b i`). It concludes
that `L ⊗[K] Hⁿ(X, F_K)` and `Hⁿ(X, F_L)` are isomorphic as `L`-modules.

## Proof

Let `J` be an injective resolution of `F_L`. Its restriction of scalars `resComplex J` is a
resolution of `res F_L` (`quasiIso_resι`) by flasque sheaves (`res_isFlasque`), hence by sheaves
acyclic for ordinary cohomology on the compact Hausdorff space `X`
(`isZero_ordinaryCohomology_of_isFlasque`). The Library's `acyclicResolutionComparisonStatement`
makes the comparison map `AcyclicResolution.resolutionComparison` of this resolution an
isomorphism (`isIso_resolutionComparison_res`). Since restriction of scalars of modules preserves
homology (`restrictScalars_preservesHomology`), this yields the `K`-linear isomorphism `rho` from
`Hⁿ(X, res F_L)` to the `n`-th homology of the global sections of `J`, an `L`-module.
`rho_smul` shows that `rho` turns the map induced by multiplication by `z ∈ L` on `F_L` into
multiplication by `z`: multiplication by `z` on `J` (`smulChain`) lies over multiplication by `z`
on `F_L` (`resι_smulChain`), `AcyclicResolution.resolutionComparison_naturality` and
`ShortComplex.mapHomologyIso_hom_naturality` transport it, and on global sections it is
`z • 𝟙` (`lcomplex_smulChain`).

The `L`-linear map `Φ` is `LinearMap.liftBaseChange` of `rho` composed with the map induced by
`φ`. Under the identification of `B →₀ Hⁿ(X, F_K)` with `L ⊗[K] Hⁿ(X, F_K)` given by the basis
(`TensorProduct.finsuppScalarLeft` and `b.repr`), `Φ` becomes, on the summand of `i`, the map
induced by `φ` followed by multiplication by `b i`. By `rho_smul` and `he` this is `rho`
composed with the map induced by `e` and the inclusion of the `i`-th summand. These assemble to
a bijection by `CompactDirectSum.lsum_cohomology_bijective`, so `Φ` is bijective. Composing with
`InjectiveResolution.isoRightDerivedObj` gives the statement.
