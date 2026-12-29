# Specializing and recovering the ordinary Lie comparison

`Langlands.Ngo.ordinarySource` proves [OrdinarySourceStatement](OrdinarySource.md) by producing data at which to test the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 1.11.1, printed pp. 21–22.

`OrdinaryPair.source_test` starts with a lift from `ordinaryFrames`. It uses `ordinaryParameter` to take a lattice chart there, to realize the fixed parameter with the required coordinates and to choose the unique character. The chart witnessing `HasCharacter` could differ from the one just chosen. The fixed point in the cup rule for that character satisfies `IsParameter`, so uniqueness identifies it with the chosen fixed point. This gives the cup rule in the desired coordinates. `ordinarySingleCount` supplies an identification of closures and one completed point for all such identifications. Specializing its parameter criterion and using uniqueness at the source again proves `InClosure` for the chosen pair of points.

`OrdinaryPair.disc_test` chooses Haar measure on the ambient centralizer and uses existence in `ordinaryNormalization` to take a matching Haar measure. It takes a disc frame and complementary half from `ordinaryResultant`. Nonvanishing of the series excludes infinite order, so casting its natural order back to the extended naturals recovers the order. The resultant formula identifies this with the intrinsic exponent. A unit series gives order zero, which is allowed.

Specializing `Comparison` at these witnesses, with resultant series $R$, gives the unit Lie identity

$$
O^\chi_{P.s}(dt)=|P.k|^{\operatorname{ord} R}\,SO_{P.t}(du).
$$

Conversely, `ordinaryNormalization` reduces the universal comparison to this pair of measures and the intrinsic exponent, with the character still arbitrary. Uniqueness identifies any admissible character with the chosen one. Substituting the order formula now gives exactly the single test.

The proof uses only the completed parameter assertion of `ordinarySingleCount`. The equivalence on the disc requires no choice of integral centralizer models or proof of finiteness of the twist groupoids. It does not establish the displayed equality.
