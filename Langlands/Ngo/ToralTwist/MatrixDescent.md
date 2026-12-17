# Matrix descent for a graded summand

`Langlands.Ngo.GradeDescent.Cocycle` describes changes of basis on an auxiliary
cover $p:X\to S$. Its matrix for two lifts $a,b$ of the same test sends
coordinate columns for $a$ to columns for $b$. Matrices commute with restriction
and the product for successive changes equals the matrix for the composite.
This is an internal construction for the vector bundles in
`ToralTwist.Linearization`. The auxiliary cover will carry linear frames in a
single degree.

## The module

`transition` uses `freePullbackIso` on both sides of `isoOfMatrices` to act on
the pullbacks of the actual free sheaf on $X$. The formula on the canonical
generators gives `transition_coords` by expanding a section in its basis.
For `transition_nat`, the section of a pulled-back generator is identified via
the comparison for composite pullbacks. The pullback of the corresponding
column is calculated by `freeBundleSectionEquiv_natural`. Finally,
`homOfMatrix_comp` converts matrix multiplication to composition of sheaf maps.
These checks give `datum` in the sense of `LineBundleFlatDescent.Datum`.

On an affine faithfully flat cover `effective` applies
`GeometricQuasicoherentDescent.exists_str` to obtain a quasi-coherent module $M$
with comparisons on all lifted tests. Assuming also that $p$ is locally of finite
presentation, `rank` descends finite local bases and obtains finite presentation
and flat stalks. At any point choose a point above it. The stalk downstairs is
free over the local ring, and after extension of scalars it is identified with
the free stalk of rank $n$ upstairs. Invariance of finite rank under this base
change gives a basis indexed by a lift of `Fin n` downstairs. Spreading out
such bases gives the prescribed fixed rank. This also works when $n=0$.

## Sections

`frame` is the free trivialization associated to a lift. The equivalence `sec`
takes columns to pulled sections, with `sec_sum` giving the expansion in the
vectors of `frame`. The restriction and change formulas `sec_natural` and
`sec_change` follow from naturality and the cocycle identity of the descent
comparisons. Applying the restriction formula to unit columns gives `map_vector`.

`map_eq` identifies `PulledSection.map` with the pullback of global sections used
in `RelativeUnipotent.SectionDescent`. To compare two sections in `sections_ext`
it suffices to pull back along $X\times_S T\to T$, which is faithfully flat.
In `glue_sections` the sections supplied for tests with lifts satisfy the
matching equation on this same cover. Affine faithfully flat descent for
sections of quasi-coherent modules gives a section downstairs. Every lifted
test factors through the cover, so this section has all the required restrictions.
