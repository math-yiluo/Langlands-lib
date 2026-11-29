# The type A₄ subgroup of a quintic root orbit

`Langlands.GroupScheme.AnisotropicQuinticRootSubgroupStatement` starts with a
simply connected affine locally finite-type group `G` over `F` and an
anisotropic maximal torus `T` split by a quintic Galois extension `L/F`.
For each root in the supplied finite reduced symmetric root datum over `L`, it
gives a simply connected absolutely almost-simple closed subgroup `D` of
absolute type \(A_4\), normalized by `T`. Its maximal torus `S` is split by
`L`. The closed map `S → T` and the inclusion `S → D` have the same composite
into `G`. On integral cocharacters over `L`, the image of `S → T` is exactly
the span of the five Galois translates of the given coroot.

`IsRootDatumOf.exists_quinticRootOrbit_typeA4Subgroup` first chooses an
\(A_4\) Cartan chain from the quintic orbit. The root and coroot traces vanish
by anisotropy and the perfect pairing. In particular the chain spans the same
rational root subspace as the full orbit. The zero-face theorem realizes that
subspace on the roots as the vanishing set of a dominant integral
cocharacter. Galois stability of this root support makes the cocharacter
centralizer Galois stable, so its closed representative descends to a
reductive subgroup containing `T`. Its derived group is `D`, and intersecting
it with `T` gives `S`.

The actual root-datum comparison for the derived centralizer identifies its
simple base over `L` with the four zero simple roots and takes each of their
coroots to the corresponding ambient coroot along `S → T`. Simple
connectedness gives integral generation by these four simple coroots. The
vanishing fifth-coroot sum gives the entire orbit span. Comparing the split
pinning with the absolute Tits index preserves all Cartan entries. Since the
\(A_4\) diagram is connected, the geometric almost-simple product has one
factor.

The construction formalizes the subgroup and torus used in the proof of
Proposition 6.25 in V. Platonov and A. Rapinchuk, *Algebraic Groups and
Number Theory* (1994), §6.8, printed pp. 394–395. The Lean proof realizes the
orbit subgroup through the derived group of an actual Levi centralizer.
