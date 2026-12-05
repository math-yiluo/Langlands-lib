# The transfer relation from a matching cuspidal summand of `L²([GL_n])`

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferAssembly`
(namespace `Langlands.Shimura.HarrisClozel`) assembles the global transfer relation
`IsDivisionAlgebraGlobalTransfer` from local and archimedean correspondences between the
components of a summand `T` of the canonical quotient `L²` of the unit group of `A` and those
of an irreducible cuspidal summand `P₂` of `L²([GL_{r+1}])`.

## Declarations

- Equivalences of composed representations: `compSymmCompEquiv`, `compCompSymmEquiv`,
  `nonempty_comp_equiv_of_equiv_comp_symm` (`ρ ≃ σ ∘ φ⁻¹` gives `ρ ∘ φ ≃ σ`),
  `nonempty_equiv_comp_symm_of_comp_equiv` (`π ∘ φ ≃ σ` gives `π ≃ σ ∘ φ⁻¹`), and `equivOfApplyEq`
  (representations with the same operators are equivalent).
- `isSplitLocalTransfer_of_summands`: if the component `X` of a presentation is, in the chart of
  the local points, equivalent to `ρ`, and `ρ` is equivalent to `τ` transported through the chart
  `s` (`divisionSplitLocalEquiv`), then `τ` is a split local transfer of `X`
  (`IsSplitLocalTransfer`).
- `isDivisionLocalTransfer_of_summands`: if `X` is, in the chart of the local points, equivalent
  to `ρ`, if `ρ` read on the matrix group is a Jacquet–Langlands partner of `σ` on `Δˣ`, and `τ`
  transported to `Δˣ` by the chart `t` is equivalent to `σ`, then `τ` is a division local transfer
  of `X` (`IsDivisionLocalTransfer`).
- `isSupercuspidal_of_summand`, `isSquareIntegrable_of_summand`: a presented component
  equivalent, in the chart, to a supercuspidal (respectively square-integrable) representation is
  supercuspidal (respectively square-integrable) in the sense of `LocalRealization`.
- `infiniteDivisionChart_symm_apply`: the two matrix charts of the infinite points of the unit
  group of `A` agree.
- `isInfiniteTransfer_of_summands`: if the canonical closure of a realization `R` is `P₂` and the
  archimedean components of the factorization data `D₂` of `P₂` and `D₁` of `T` are unitarily
  equivalent through the matrix charts, then `T` is in the infinite transfer relation with the
  band completion of `R` (`isInfiniteTransfer_of_canonicalConstituent`).
- `exists_globalTransfer_of_matchingSummand`: suppose that at `p₁` the component of `D₂` is
  equivalent to a supercuspidal `ρ₀` with Jacquet–Langlands partner `σ₀`, equivalent through the
  chart `t₁` to the component of `D₁`; that at `p₂` the component of `D₂` is square-integrable
  with a partner `B`, equivalent through `t₂` to the component of `D₁`; that at every other
  finite place the components are equivalent through the chart `s p`; and that the archimedean
  components are unitarily equivalent through the charts. Then there are a cuspidal realization
  `S`, a presentation `Q`, a unitary central character `χ` and the band form `b` with
  `IsSupercuspidalTransferSource Q p₁ p₂` and
  `IsDivisionAlgebraGlobalTransfer A Q p₁ p₂ χ hχ hSχ b hb hCST hD T`.
- `exists_globalTransfer_of_member`: the same, for `T` the member `P₁ i₀` of a Hilbert sum
  regarded as a subrepresentation (`subrepresentationOfIrreducible`).

## Proof of `exists_globalTransfer_of_matchingSummand`

`exists_presentedRealization_of_summand` gives `S`, `Q`, `χ`, `b`, the triviality on the split
centre, the canonical completion, `V_S = P₂`, irreducible admissible components of `Q`, and
equivalences of these components with those of `D₂`. The source conditions follow from
`isSupercuspidal_of_summand` and `isSquareIntegrable_of_summand`. At each finite place the
constituent of `T` is the component of `D₁`, embedded in `T` by `D₁.embedding`
(`exists_localIntertwiningMap_of_range_le`); the local transfer relations are
`isDivisionLocalTransfer_of_summands` at `p₁`, `p₂` and `isSplitLocalTransfer_of_summands`
elsewhere; the infinite relation is `isInfiniteTransfer_of_summands`.
