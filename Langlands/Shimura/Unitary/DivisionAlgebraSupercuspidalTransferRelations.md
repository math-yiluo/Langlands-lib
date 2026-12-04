# Two division places, supercuspidal classes and the global transfer relation

Module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalTransferRelations` (namespace
`Langlands.Shimura.HarrisClozel`) defines the datum, the two classes and the relation used by
the four statements of the simple global Jacquet–Langlands correspondence for a central division
algebra over a number field:
`DivisionAlgebraSupercuspidalGlobalTransferStatement` (transfer from `GL_{r+1}`),
`DivisionAlgebraSupercuspidalInverseTransferStatement` (transfer to `GL_{r+1}`),
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` (multiplicity one) and
`DivisionAlgebraSupercuspidalRigidityStatement` (rigidity). It contains no theorem.

## Notation from the Library

`F` is a number field, `A` a finite-dimensional `F`-algebra, `FinitePlace F` the finite places.
`CompletedAlgebra F A p = F_p ⊗[F] A`. `IsDivisionAt F A p` says that every nonzero element of
`F_p ⊗[F] A` is a unit, and `IsSplitAt F A p (r + 1)` that `F_p ⊗[F] A` is isomorphic to
`M_{r+1}(F_p)` as an `F_p`-algebra (module `Langlands.Shimura.Unitary.FiniteScalarExtension`).
`divisionGroup (E := F) (A := A)` is the unit group scheme of `A` over `F`, and
`canonicalL2RightAction F G hCST hG` the right regular representation of `G(𝔸_F)` on the
canonical quotient `L²(A_G G(F) \ G(𝔸_F))`. `IsClosedIrreducible`, `IsDivisionLocalTransfer`,
`IsSplitLocalTransfer` and `IsInfiniteTransfer` are those of
`Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement`, and `IsFiniteConstituent` that of
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`.

## Definitions

- `IsTwoPlaceDivisionDatum A r v₀ v₁`: `v₀ ≠ v₁`; `A` is division at `v₀` and at `v₁`
  (`IsDivisionAt`); at every finite place `p` other than `v₀`, `v₁` it splits
  (`IsSplitAt F A p (r + 1)`); and `InfiniteAdeleRing F ⊗[F] A` is isomorphic to
  `M_{r+1}(InfiniteAdeleRing F)` as an algebra over `InfiniteAdeleRing F`, that is, `A` splits at
  every infinite place. Over a totally complex field the last condition holds for every central
  simple algebra; over a field with real places it excludes ramification at the real places.
- `IsSupercuspidalTransferSource P v₀ v₁`, for a spectral presentation `P` of a cuspidal
  realization `S` of `GL_{r+1}` over `F` (the adele quotient of `F` being compact): `S` is trivial
  on the positive split centre (`CuspidalPairPoles.IsTrivialOnSplitCentre`), every finite local
  component `P.localComponent p` is irreducible and admissible, the component at `v₀` is
  supercuspidal (`LocalRealization.IsSupercuspidal`) and the component at `v₁` is
  square-integrable (`LocalRealization.IsSquareIntegrable`).
- `IsDivisionAlgebraGlobalTransfer A P v₀ v₁ χ hχ hSχ b hb hCST hG T`, for `P` as above, a
  unitary character `χ` of the idele class group that is the central character of `S`, a unitary
  form `b` on `S` computing the determinant-band inner product, and a subrepresentation `T` of
  the canonical quotient `L²` of the unit group of `A`. It is the conclusion of
  `HarrisClozelSupercuspidalGlobalJLStatement` for the summand `T`, with `v`, `w` replaced by
  `v₀`, `v₁`:
  - at every finite place `p` an irreducible admissible representation `τp` of the local points
    of the unit group embeds by an injective equivariant linear map into the restriction of `T`
    along the inclusion of the local points at `p`;
  - at `p = v₀` and `p = v₁`, `τp` is a division local transfer of `P.localComponent p`
    (`IsDivisionLocalTransfer`: in a chart of the completed division algebra the two
    representations form a Jacquet–Langlands pair, `completionJacquetLanglandsPair`);
  - at every other finite place, `τp` is equivalent to `P.localComponent p` in a matrix chart of
    the completed algebra (`IsSplitLocalTransfer`);
  - at infinity, the restrictions of the adelic Hilbert completion of `S` (with `χ` and `b`) and
    of `T` to the archimedean points contain a common closed irreducible constituent, through an
    algebra chart of `InfiniteAdeleRing F ⊗[F] A` (`IsInfiniteTransfer`).
- `IsSupercuspidalDivisionSummand A r v₀ T`: there are a representation `ρ` of `GL_{r+1}(F_{v₀})`
  and a representation `τ` of the local points of the unit group at `v₀` such that `ρ` is
  supercuspidal (`GeneralLinear.IsSupercuspidal`: admissible with vanishing Jacquet modules for
  all proper block parabolics and their conjugates), `τ` is a finite constituent of `T` at `v₀`
  (`IsFiniteConstituent`: irreducible, admissible and embedded equivariantly), and `ρ`, `τ` are in
  the division local transfer relation at `v₀`. The irreducibility and essential square
  integrability of `ρ` are part of that relation (`IsJacquetLanglandsPair`).

## Sources

The global comparison behind these definitions is that of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples `p`-adiques*, in Bernstein–Deligne–Kazhdan–
Vignéras, *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, §B.1.a–c,
printed pp. 78–79 (source `bdkv-1984-representations-local-field`, printed page = PDF
page − 4). There the test functions on `GL(n)` and on the inner form agree outside the finite set
`S` of places where the algebra ramifies, one local factor is a supercuspidal function at a place
outside `S`, and the local factors at a place of `S` are supported on the regular elliptic
elements. In the present datum the supercuspidal factor sits at the division place `v₀`, where
it is a truncated coefficient of a supercuspidal representation matched with a coefficient of its
Jacquet–Langlands partner (`SupercuspidalCoefficientDivisionMatchingStatement`), and the
regular elliptic support sits at the second division place `v₁`
(`DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`, which also needs the splitting of
`A` at every other place). The local relation at the places where `A` is division is the local
Jacquet–Langlands correspondence in the form of the character relation of
`IsJacquetLanglandsPair` (DKV, introduction, printed p. 34, and §B.2.a, printed p. 83). At the
split places and at infinity the components agree, as in Flath, *A comparison of the automorphic
representations of GL(3) and its twisted forms*, Pacific J. Math. 97 (1981), Theorem 2, printed
p. 374 (source `flath-1981-gl3-twisted-forms`), and Clozel, *Représentations galoisiennes
associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991),
Théorème 3.3 (i), printed p. 108 (source `clozel-1991-selfdual-galois`).

The class `IsSupercuspidalTransferSource` asks for a supercuspidal component at `v₀` and a
square-integrable component at `v₁`, the hypotheses of Clozel, Théorème 3.3 (i), at the places
where `A` ramifies, with supercuspidality at one of them. It does not ask for square
integrability at `v₀`: a supercuspidal component of a cuspidal realization with a unitary form is
square-integrable (`LocalRealization.isSquareIntegrable_of_isSupercuspidal` with
`CuspidalSpectralPresentation.localComponent_isUnitarizable`). The class
`IsSupercuspidalDivisionSummand` conditions the component at `v₀` only; every irreducible
representation of the units of a local division algebra is the partner of an essentially
square-integrable representation of `GL_{r+1}` (DKV, introduction, printed p. 34), so no
condition is put at `v₁`.
