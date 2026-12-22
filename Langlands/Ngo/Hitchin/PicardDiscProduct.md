# The stack kernel as the product of the local kernels

Source: B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §§4.8.2 and 4.9.1 (pp. 68–70). For a map `j : J ⟶ H` of smooth
commutative group schemes over a curve which is an isomorphism away from finitely
many points, Ngô computes the kernel of `Bun_J ⟶ Bun_H` as the product of the
corresponding local kernels on the formal discs at these points, and deduces its
dimension as the sum of the local dimensions.

This file contains one abbreviation and two statements; it proves neither
statement.

## Setting

`X` is a scheme over a field `k`, `t : Spec Ω ⟶ Spec k` is a geometric point, and
`X_Ω = family X (Over.mk t)` is the geometric curve. `geometricCurve X t` is `X_Ω`
viewed as a scheme over `Spec Ω` through `projection X (Over.mk t)`. The group
schemes `J` and `H` live over `X_Ω`, and `j : J ⟶ H` is a homomorphism of
commutative group schemes. The stack kernel, its representations
(`PicardKernelRepresentation`) and the global defect (`HasGlobalDefect`) are those of
`Langlands.Ngo.Hitchin.PicardKernel`: an object of the kernel over a test `T` is a
`J`-torsor on `X_Ω ×_Ω T` together with a `J`-equivariant map to `H`, i.e. a
trivialization of the `H`-torsor induced along `j`. The local kernels are specified
by `IsPicardDiscKernel` of `Langlands.Ngo.Hitchin.CameralPicardDefect`: a smooth
affine commutative group scheme `Q` over `Spec Ω` with a `KernelPresentation` of the
fibre over the base point of the map of affine Grassmannians induced by `j` on a
formal disc.

## Statements

Both statements are for a scheme `X` over a field `k` which is smooth of relative
dimension one and separated, an algebraically closed field `Ω` with a point
`t : Spec Ω ⟶ Spec k`, and every homomorphism `j : J ⟶ H` of commutative group
schemes over `X_Ω`.

- `PicardDiscProductStatement`: `HasPicardDiscProduct X t j` holds. Unfolded
  (Ngô §4.9.1): if `J` and `H` are smooth and affine over `X_Ω`, `j` is an
  isomorphism over an open `V`, the `Ω`-points of `X` whose marks lie outside `V`
  form the finite set `S`, and at each `x ∈ S` some formal disc centred at `x`
  carries a local kernel `Q x` in the sense of `IsPicardDiscKernel`, then the stack
  kernel has a `PicardKernelRepresentation` whose group is isomorphic to
  `GroupScheme.pi Q`.
- `PicardDiscDefectStatement`: under the same hypotheses, if moreover
  `topologicalKrullDim (Q x) = n x` for each `x ∈ S`, then
  `HasGlobalDefect (geometricCurve X t) j (∑ₓ n x)` holds, and the stack kernel has
  a `PicardKernelRepresentation` with smooth group isomorphic to
  `GroupScheme.pi Q`.

Ngô works with a smooth projective curve; the statements here only assume
smoothness of relative dimension one and separatedness. The intended construction
on affine tests is Beauville–Laszlo gluing at the marked points
(`FamilyDisc.indexedPairGluing` in `Langlands.Ngo.FamilyDiscIndexed`, which uses
the Cartier diagram `FamilyDisc.CartierDiagramStatement` of
`Langlands.Ngo.FamilyDiscPatch`, stated for smooth separated curves over a perfect
field): away from `S` the torsor is trivialized through `j`, and the remaining
data at each disc is exactly a point of the local kernel. The module
`Langlands.Ngo.Hitchin.PicardDiscReduction` states the refinement identifying each
factor with the local reduction at a chosen disc.
