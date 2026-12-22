# Local reductions of objects of the stack kernel

Source: B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §§4.8.2 and 4.9.1 (pp. 68–70): the isomorphism between the kernel
of `Bun_J ⟶ Bun_H` and the product of the local kernels sends a `J`-torsor with a
trivialization of the induced `H`-torsor to its restrictions to the formal discs at
the points where `j` is not an isomorphism, framed on the punctured discs by the
trivialization.

This file contains definitions, two lemmas about them and one statement; it does
not prove the statement.

## Setting

`X` is a scheme over a field `k`, `t : Spec Ω ⟶ Spec k`, and
`X_Ω = family X (Over.mk t)` is the geometric curve, viewed over `Spec Ω` as
`Over.mk (projection X (Over.mk t))`; `j : J ⟶ H` is a homomorphism of commutative group schemes over
`X_Ω`, and objects of the stack kernel over a test `T` (`picardKernelFiber`) are
`J`-torsors on `X_Ω ×_Ω T` with a `J`-equivariant map to `H`.

## Definitions

- `discTest A` is `Spec A` as a scheme over `Spec Ω`, for an `Ω`-algebra `A`.
- `FormalDisc.familyMap d A` is the map `Spec A⟦t⟧ ⟶ X_Ω ×_Ω Spec A` whose
  first component is given by the constant power series `A ⟶ A⟦t⟧` and whose
  second component is the coefficient extension `Spec A⟦t⟧ ⟶ Spec Ω⟦t⟧ ⟶ X_Ω` of
  the disc `d`. The lemma `FormalDisc.familyMap_condition` is the commutativity that
  defines it, and `FormalDisc.familyMap_snd` computes its second component.
- `FormalDisc.groupComparison d A J` identifies the two group schemes on
  `Spec A⟦t⟧` obtained from a group scheme `J` over `X_Ω`: the base change of the
  local group `J|_{Spec Ω⟦t⟧}` along the coefficient extension (the group
  `discGroup` used by the affine Grassmannian of `Langlands.GroupScheme.Loop`), and
  the restriction along `familyMap d A` of the base change of `J` to
  `X_Ω ×_Ω Spec A`. It is the composite of two instances of
  `Descent.pullbackComparison`.
- `IsDiscReduction j F d c` says that the point `c` of the affine Grassmannian of
  `J|_{Spec Ω⟦t⟧}` with coefficients in `A` is the local reduction of the object `F`
  of the stack kernel over `Spec A` at the disc `d`: `c` is the class of a framed
  torsor `y` together with an equivariant map (along `groupComparison`) from the
  torsor of `y` to the restriction of the torsor of `F` to `Spec A⟦t⟧`, such that
  the equivariant map of `F` to `H` sends the frame of `y` on the punctured disc
  `Spec A((t))` to the unit section of `H`. When the punctured disc maps into the
  locus where `j` is an isomorphism, this determines the frame: it is the
  restriction of the section of the torsor of `F` that the trivialization sends to
  `1`.
- `HasPicardDiscReduction j` refines `HasPicardDiscProduct X t j` (from
  `Langlands.Ngo.Hitchin.CameralPicardDefect`) by fixing the discs and the local
  presentations. Under the hypotheses of `HasPicardDiscProduct` (smooth affine `J`
  and `H`, an open `V` of `X_Ω` over which `j` is an isomorphism, and the finite
  set `S` of `Ω`-points of `X` whose marks lie outside `V`), for discs `d x`
  centred at the points `x ∈ S` and `KernelPresentation`s `P x` of the local
  kernels by group schemes `Q x` over `Spec Ω`, it asserts a
  `PicardKernelRepresentation` `R` of the stack kernel and an isomorphism
  `e : R.group ≅ ∏ₓ Q x` such that, for every `Ω`-algebra `A`, every object `F` of
  the kernel over `Spec A` and every `x ∈ S`, the `x`-component of the point of `R`
  given by `F` is sent by `P x` to the local reduction of `F` at `d x`. The
  hypotheses that the base changes of `J` and `H` to the discs are affine and
  smooth follow from those on `J` and `H`; they appear so that the local Picard law
  and the map of affine Grassmannians in the type of `P x` elaborate.

## Statement

`PicardDiscReductionStatement`: for a scheme `X` over a field `k` which is smooth
of relative dimension one and separated, an algebraically closed field `Ω` with a
point `t : Spec Ω ⟶ Spec k`, and every homomorphism `j : J ⟶ H` of commutative
group schemes over `X_Ω`, `HasPicardDiscReduction j` holds. Choosing a disc and a
presentation at each point of `S` (which exist under the hypotheses of
`HasPicardDiscProduct`), it implies `HasPicardDiscProduct X t j`.
