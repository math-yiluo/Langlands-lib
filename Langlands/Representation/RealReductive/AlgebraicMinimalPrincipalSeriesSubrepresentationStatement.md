# Algebraic subrepresentation in a minimal principal series

`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` is S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md).
It concerns a linear real reductive group of inner type and a fixed minimal
parabolic pair. An abstract irreducible `(𝔤_ℂ, K)`-module with a specified
infinitesimal character admits an injective compact and Lie intertwiner into
the Harish-Chandra module of a minimal principal series. The inducing
representation is an irreducible finite-dimensional unitary representation
of the zero Levi.

`ParabolicPair.IsMinimal` expresses maximal abelianness of the split part in
the dagger-fixed subspace of the real Lie algebra. `MinimalPrincipalSeriesData`
records the inducing representation `σ` and the complex exponent `ν`. Its
Fréchet representation uses the Hilbert completion of the compact restrictions
of the normalized covariant functions, with the action
`(g F)(x) = F(g⁻¹ x)` extended continuously from those functions. A witness of
`d.HarishChandraModule` records the actions on the smooth `K`-finite vectors
and their agreement with the representation and its differentiation, via
`IsHarishChandraModuleOf`.

The algebraic source is Wallach, *Real Reductive Groups I* (1988),
Theorems 3.8.2–3.8.3, printed pp. 97–100. The passage from finite generation
and scalar central action to admissibility uses 3.4.1 and 3.4.7, pp. 82–84.
The first nilradical quotient is finite-dimensional by 3.7.2, p. 96, and
its nonvanishing gives an inducing quotient to which Frobenius reciprocity
applies. The compact picture and the inducing normalization are as in
Wallach, §2.2.6–2.2.7, pp. 50–51, and Knapp, *Representation Theory of
Semisimple Groups* (1986), §VII.1, pp. 167–169.
