# Split bounds in coordinates over the field of definition

Let $C$ be a chart and $j:l\to F^{\rm sep}$ an embedding over $F$.
`Chart.RationalOver.exists_coordinates` proves that, if the chart is
rational over $j$, the image of every vector $Y$ of $\operatorname{Lie}(G_l)(l)$
has the form
$$
  j_*Y=C.\mathrm{expand}(j\circ X,\ a\mapsto j(z_a)),
  \qquad X\in\operatorname{Hom}_{\mathbb Z}(D.X,l),\quad z\in l^R .
$$
Here `lieAlongEmbedding` is $j_*$. Its injectivity follows from
`Lie.lieKernelMapLinear_injective_of_injective` and the linear comparison
for base change.

## Descent

The argument adapts the coefficient descent of `FacetCoordinatesProof`
to an arbitrary field of definition. Take the unique geometric coordinates
of $j_*Y$. Each automorphism $\sigma$ fixing $j(l)$ fixes $j_*Y$ by
`Lie.kernelCoefficientMap_comp`. By `Chart.RationalOver.smul_expand` the
action on the expansion is entrywise. This uses the tangent condition for
the toral summand and semilinearity together with the root condition on
each root line. Hence all the coordinates are fixed. Mathlib's
`InfiniteGalois.fixedField_fixingSubgroup` for `j.fieldRange` puts them in
$j(l)$. Choose preimages in $l$. Injectivity of $j$ proves additivity and
integral linearity of the toral preimages.

## Change of normalization

Now assume $l/F$ is finite Galois with extending valuation and ramification
index $e$. For the extended additive valuation $\nu_F$ of $F$ and the
normalized additive valuation $\nu_l$ of $l$, `le_embedding_valuation_iff`
proves
$$
  s\le\nu_F(j(a))\quad\Longleftrightarrow\quad es\le\nu_l(a).
$$
At zero both valuations are infinite. For $a\ne0$,
`algebraicExtensionAddValuation_algHom` and
`algebraicExtensionAddValuation_unit_eq` identify the left valuation with
$\operatorname{ord}_F(N_{l/F}a)/[l:F]$. The identity
`weilNorm_localFieldOrder` from `TameDescent.WeilRestrictionCentralizer`
gives $e\operatorname{ord}_F(N_{l/F}a)=[l:F]\operatorname{ord}_l(a)$.
Use positivity of $e$ and of the degree to compare the thresholds.

`Chart.splitBound_expand_embedding_iff` cancels the expansion against
its inverse and applies this comparison separately to each inequality of
`Chart.splitBound` in `FacetBase`. The two thresholds over $l$ are $ed$
and $e(d-v(a))$. This gives the change of depth in the split formula
discussed in `FacetTameSplitPoint` without assuming an identification of
the chart coordinates with a pinned basis.
