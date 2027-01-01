# Simultaneous realization of the spaces of a Levi product

`Langlands.Endoscopy.MW.LeviSpaceProductStatement` passes from the group
realization of Mœglin and Waldspurger, volume 1, I.3.3, page 60 after
(1), to the twisted spaces and their correspondence.

Let $B$ be a Levi chart over a field of characteristic zero, with dense
Weil image and finite geometric outer order of the ambient twist. Let
$E$ be a product of the Levi datum $D$ at a central parameter. Suppose
the defining matrix cocharacter has image in the dual group of $D$ and
`RealizesLeviInclusion` holds for the two extensions and this cocharacter.
These are the group conclusions supplied by `RationalProducts` at the
admissible parameters.

Then `LeviChart.SpaceProduct` holds. There are quasi-split models with
rational pinnings of the ambient endoscopic group and a standard Levi,
a dual embedding realizing a cocharacter centralizer and a prescribed
map of dual tori. Both extensions have pinned models, with the smaller
representation obtained by restriction. There exists a Levi matrix norm.
Every such norm on these models extends to an ambient matrix norm with
its conjugator given by the source dual inclusion. The two norms form a
square over the cocharacter map of the standard face.

For each such extension furnished by the statement there are induced
endoscopic spaces and an embedding satisfying `LeviNorm.Correspondence`.
This includes equivariant geometric matching and the rational comparison
at fixed points, with the ambient strong regularity restriction of I.1.8.
The Levi space for the identity twist in `SpaceProduct` specifies the
group inclusion. The twists in the rational comparison come from the
fixed points of the induced spaces.
