# Every summand of the supercuspidal division class comes from `GL_{r+1}`

`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalInverseTransferStatement` is the
surjectivity half of the simple global Jacquet–Langlands correspondence for a central division
algebra with two division places. The module states it and does not prove it.

## Statement

Let `F`, `A`, `r`, `v₀`, `v₁`, `hCST`, `hG` be as in
`DivisionAlgebraSupercuspidalGlobalTransferStatement`: `A` is a central division algebra of
dimension `(r + 1)²` over the number field `F` with `IsTwoPlaceDivisionDatum A r v₀ v₁`. Let `T`
be a closed irreducible subrepresentation of the canonical quotient `L²` of the unit group `G`
of `A` with `IsSupercuspidalDivisionSummand A r v₀ T`: some finite constituent of `T` at `v₀` is
the local Jacquet–Langlands partner (`IsDivisionLocalTransfer`) of a supercuspidal
representation of `GL_{r+1}(F_{v₀})`.

Then there are a cuspidal realization `S` of `GL_{r+1}` over `F`, a spectral presentation `P` of
`S`, a unitary idele class character `χ` that is the central character of `S` and a unitary form
`b` on `S` computing the determinant-band inner product such that

- `IsSupercuspidalTransferSource P v₀ v₁`: `S` is trivial on the positive split centre, every
  finite component of `P` is irreducible and admissible, the component at `v₀` is supercuspidal
  and the component at `v₁` is square-integrable;
- `IsDivisionAlgebraGlobalTransfer A P v₀ v₁ χ hχ hSχ b hb hCST hG T`: `T` is related to `P` at
  every finite place and at infinity exactly as the summand produced by
  `DivisionAlgebraSupercuspidalGlobalTransferStatement`.

No condition is put on `T` at `v₁`. The square integrability of the component of `P` at `v₁` is
part of the conclusion.

## Sources

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, 1984
(source `bdkv-1984-representations-local-field`, printed page = PDF page − 4): §B.1.b, printed
pp. 78–79, the trace identity with the places outside a finite set separated; §B.1.c 2),
printed p. 79, a generic representation of `GL(n)` whose character does not vanish on the
elliptic set is square-integrable, by Shalika's theorem and Zelevinsky's classification. Flath,
*A comparison of the automorphic representations of GL(3) and its twisted forms*, Pacific J.
Math. 97 (1981), Corollary 6.4, printed pp. 398–399 (source `flath-1981-gl3-twisted-forms`):
every irreducible summand of the division side has a cuspidal partner with the same components
outside the ramified places, special or supercuspidal at them. Badulescu, *Global
Jacquet–Langlands correspondence, multiplicity one and classification of automorphic
representations*, Invent. Math. 172 (2008), Theorem 5.1 (a), printed p. 413 (source
`badulescu-2008-global-jl`), for all discrete series by the comparison of the discrete parts.

The supercuspidal component at `v₀` restricts the statement to the class reached by the simple
trace comparison with a cuspidal factor at `v₀`
(`DivisionAlgebraCuspidalSimpleTraceComparisonStatement`).
