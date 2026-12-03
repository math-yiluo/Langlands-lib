# A schematic neighbourhood at an atlas point of codimension at most one

`AffineAtlasSchematicOpenInCodimensionOneStatement` concerns a separated
algebraic space over the spectrum of a Noetherian ring. Its atlas is a
chosen affine scheme, étale and surjective over the space and locally of
finite type over the base. If the atlas stalk at `y` has Krull dimension
at most one, the proposition provides an open immersion from a scheme
into the space and a factorization of the atlas map on an open neighbourhood
of `y` through that scheme. This is the atlas formulation of the schematic
neighbourhood in the finite-type affine-base setting.
[Stacks Project, Lemma 72.9.3 (0ADD)](https://stacks.math.columbia.edu/tag/0ADD)

The proof chooses weak Chow data from the atlas. The Chow source has
affine neighbourhoods of finite sets, and its proper pullback to the
atlas has finite residue field extensions at the source's generic points.
`exists_isFinite_morphismRestrict_of_finite_generic_residueFieldMap`
then gives an affine open `V` of the atlas containing `y` over which
the pullback of the proper cover is finite.

The fppf sheafified image of `V` is an open subspace, and `V` itself
is a surjective étale atlas of this image. The restriction of the Chow
cover lifts to an open subscheme of the original cover source. Its
projection becomes finite on the chart `V`, so it is represented by finite
morphisms by étale descent. Surjectivity comes from the original cover.
The image is quasi-compact by its affine atlas and quasi-separated by
its closed diagonal. The finite-surjective descent theorem for affine
neighbourhoods of finite sets now represents the image by a scheme.
The chosen atlas open maps to that representing scheme by Yoneda.

The retained Stacks Project source `stacks-schematic-locus-in-codimension-one`
(SHA-256 `45c360da0d8cfd2cef9e4c8f1bfd82c8820ba50813ffcb9a9c73e6667a733694`)
contains `0ADD.html` and the codimension-one finiteness lemma in
`0AB7.html`. The proof combines the finite-cover method with the finite
neighbourhoods of the particular weak Chow source.
