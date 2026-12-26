# Frame covers over finite locally free markings

This module extends the single-section construction of `Langlands.Ngo.Hitchin.PicardModel.FramedAtlas`
to finite locally free markings. It applies to a finite subscheme on
a curve over a field, including a thickening of a finite set of points.

For a test torsor, restrict its total space to the marked scheme.
It remains smooth, affine and surjective. `FiniteMarks.frames` takes the
Weil restriction along the marking to obtain a smooth affine surjection
onto the test scheme. Pull the universal section back along the cartesian
square identifying the mark after this change of test. Composing with the
projection to the original torsor gives a map over the mark.

`FiniteMarks.exists_map` proves that every map to the test torsor over a
restricted mark factors through this construction. Use the inverse of
the cartesian comparison to give a section of the restricted torsor on
the pullback. Representability gives a map to the frame scheme, and the
two projections characterize the compatibility of the comparison with
this map. `FiniteMarks.cover` interprets the resulting universal map as
a frame of the reindexed torsor.

If the group has geometrically connected fibres, the torsor and its
restriction to the marking have geometrically connected fibres as well.
`FrameWeil.geometric` then gives geometric connectedness of the scheme
of frames. `FiniteMarks.cover_geometric` carries this conclusion to the
chosen cover, preserving its universal frame and lifting property.

`baseMarks` uses the base changes of a map over the original base.
When its source is finite, flat and locally of finite presentation over
the base, the pullback squares for curve families give `baseFiniteMarks`.
Given a scheme classifying framed bundles for this marking, `finiteAtlas`
applies the overlap argument to obtain a family atlas on unframed classes.
`ReductionAtlas.of_framed` assumes the classifying scheme locally of
finite type and a reduction of its universal torsor after a smooth
surjective change of parameters. Refining the atlas by this map yields a
chart carrying the reduction. The construction does not assert existence
of the classifying scheme or the reduction.
