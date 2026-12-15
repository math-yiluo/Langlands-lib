# The single-factor Tate comparison

`singleLocalFrame` identifies the centralizer with the acting field by
bijectivity of its scalar map. The centralizer thus has dimension one over
that field. `virtualTateChart` provides the faithful local action and
identifies its image with the full commutant. Applying `virtualEndRank`
with multiplicity one gives both the dimension equality and an equivariant
identification with the regular module at every prime away from $p$.

`virtualSingleFrame` uses the dimension equality at one such prime and
`Tate.geometricAdelicRank` to obtain an initial linear identification over
the away adeles. `awayAction` gives the adelic linear action of rational
endomorphisms. At a retained place the Tate projection is surjective, since
a vector supported only at that place belongs to the restricted product.
Composing the projection with the inverse local identification gives a
surjective map to the local regular module. Its scalar and field
equivariance follow from compatibility of Tate evaluation with adelic
scalars and rational morphisms. `virtualAdelicField` now gives the single
equivariant frame over the away adeles.
