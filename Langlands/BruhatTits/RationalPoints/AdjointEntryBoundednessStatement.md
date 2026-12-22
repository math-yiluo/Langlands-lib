# Boundedness from bounded adjoint entries in the norm kernel

`AdjointEntryBoundednessStatement` is an internal boundedness criterion for
rational points of a connected reductive group. The file states it and does
not prove it.

Let `F` be a nonarchimedean local field, `G` a connected reductive group over
`F`, and `c : Lie.FiniteCoordinates G d` finite coordinates on the Lie algebra
of `G`, so that `Lie.adjointRepresentation c` is the adjoint representation
`Ad : G → GL_d` in these coordinates. Let `S` be a subgroup of `G(F)`
contained in `Plancherel.rationalCommonNormKernel G`, the common kernel of the
normalized absolute values `|χ(g)|` of all `F`-rational characters `χ` of `G`.
If every matrix entry `Ad(g)_{ij}`, `g ∈ S`, is bounded in valuation by a
constant depending only on `(i, j)` (the predicate
`MatrixRepresentation.HasBoundedRationalEntries`), then `S` is algebraically
bounded in `G(F)`: every regular function on `G` is bounded on `S`.

The statement holds in every characteristic, and no hypothesis that `S` is
closed is made. The coordinates `c` are arbitrary; bounded entries in one
system of coordinates are bounded entries in any other, because two systems
differ by a fixed invertible matrix.

## Mathematical origin

The criterion combines the following facts; it is not a numbered assertion of
a single source.

1. Let `Z` be the centre of `G`. By Milne, *Algebraic Groups* (2022
   corrected reprint, source `milne-2022-algebraic-groups`), Proposition
   14.23, printed p. 285, the quotient `ker(Ad)/Z` is unipotent; the Library
   states this for smooth connected affine groups as
   `Lie.SmoothAdjointKernelCenterQuotientStatement` and proves it as
   `Lie.smoothAdjointKernelCenterQuotient`. For reductive `G` this quotient
   is a unipotent normal subgroup of the adjoint group `G/Z`, which has no
   nontrivial smooth connected unipotent normal subgroup, so `ker(Ad)/Z` is
   finite. Hence `Ad` factors through a homomorphism `G/Z → GL_d` with finite
   kernel, which is a finite morphism onto its closed image.
2. Since `S` is a subgroup, the inverse entries of `Ad(g)` are the entries of
   `Ad(g⁻¹)`, so `Ad(S)` is bounded in `GL_d(F)`
   (`MatrixRepresentation.isAlgebraicallyBounded_image_of_entries`).
   Finite morphisms reflect boundedness (Kaletha–Prasad, *Bruhat–Tits
   theory: a new approach*, 2023, source
   `kaletha-prasad-2023-bruhat-tits-new-approach`, Lemma 2.2.10, printed
   p. 72), so the image of `S` in `(G/Z)(F)` is bounded.
3. The preimage of a bounded set of `(G/Z)(F)`, intersected with the norm
   kernel, is bounded:
   `BruhatTits.RationalPoints.AdjointNormKernelBoundedPreimageStatement`,
   proved as
   `BruhatTits.RationalPoints.isAlgebraicallyBounded_adjoint_preimage_inter_normKernel`.

In characteristic zero the kernel of `Ad` is the centre
(`Endoscopy.Weighted.IntegralExponential.kernel_eq_center`), step 1 is not
needed, and step 2 is
`BruhatTits.RationalPoints.isAlgebraicallyBounded_adjoint_image_of_kernel_eq_center`.
In positive characteristic `ker(Ad)` can be strictly larger than `Z`, for
instance by a non-central infinitesimal subgroup, and the finiteness of step 1
is what replaces this equality.

The norm-kernel hypothesis cannot be dropped: the central torus of `GL_n`
acts trivially under `Ad` and its rational points are unbounded. Reductivity
cannot be dropped either: in `G_a ⋊ G_m` with `t · x = t^p x` over a field of
characteristic `p`, the adjoint action on the Lie algebra does not see the
unipotent direction, and the bounded-entry subgroup `F ⋊ 1` is unbounded.
