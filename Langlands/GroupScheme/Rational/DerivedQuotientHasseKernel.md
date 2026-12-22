# Kernel reduction against a family of scalar extensions

This module extends the kernel reduction of
`Langlands.GroupScheme.Cocycle.isTrivial_of_quotient_and_baseChange`
(module `Langlands.GroupScheme.Rational.FiniteSeparableCocycleKernelReduction`)
from one scalar extension to a family of them. It then specializes the result
to the real places of a number field. That module implements the neutral-fibre
step of Milne, *Algebraic Groups* (2017), Theorem 25.71. Here the step is
repeated simultaneously over all tests of the family.

## Compatible trivializations

`Cocycle.exists_quotient_correction` treats one test `p : S' ⟶ S` with cover
`V` and map `r : (Over.map p).obj V ⟶ U`, where `V.hom` is an effective
epimorphism. Fix a trivializing cochain `v` of the quotient image `ξ.map q` and
a trivializing cochain `f` of the base change `ξ.baseChange p V r`. Then there
is a quotient point `c` over `S'` with the following property. Let `y` be a
base quotient point and `h` a point of `G` over `S'` such that `c · q(h)` is
the pullback of `y`. Then the corrected cochains `f · h` and `v · y` have the
same quotient image on the compatible cover. The point `c` is the section
descended from `v'⁻¹ · q(f)`, where `v'` is `v` transported along `r`. The
argument is the one in `Cocycle.exists_compatible_quotient_trivializations`
(module `Langlands.GroupScheme.CocycleQuotientCorrection`), with the choice
of `y` and `h` postponed.

`Cocycle.exists_compatible_quotient_trivializations_family` takes a family of
tests `pᵢ : S'ᵢ ⟶ S`. It assumes that for every family `c` of quotient points
over the `S'ᵢ` there is one base quotient point `y` whose pullback lies, for
every `i`, in the translate `Cocycle.quotientPointTranslate q (pᵢ) (cᵢ)`.
Under this assumption a quotient trivialization `v` and trivializations `fᵢ`
of all the base changes exist whose images agree on each compatible cover.
The proof applies the one-test lemma for each `i`, obtains a common `y` and
points `hᵢ`, and corrects `v` by `y` and each `fᵢ` by `hᵢ`.

## The reduction over a field

`Cocycle.isTrivial_of_quotient_and_baseChanges` works over a field `k`. Let
`q : G ⟶ Q` be smooth and surjective and let `pᵢ` be a family of tests
satisfying the common-translate assumption above. Assume that a cocycle of
`kernel q` on a finite separable extension is trivial once all its base
changes along the `pᵢ` are trivial. Then a cocycle of `G` on a finite separable
extension `L` is trivial if its quotient image and all its base changes along
the `pᵢ` are trivial.

The proof follows `Cocycle.isTrivial_of_quotient_and_baseChange`. It obtains
compatible trivializations from the family lemma. The quotient cochain lifts
to `G` after passing to a finite separable extension `E` of `L`, because the
fibre of the smooth surjection over it is smooth and nonempty. It then forms
the kernel twist `Cocycle.kernelTwist` of the refined cocycle by the lifted
cochain. By `Cocycle.isTrivial_kernelTwist_baseChange`, each base change of
the kernel twist along `pᵢ` is trivial. The kernel hypothesis makes the
twist trivial, `Cocycle.isTrivial_of_kernelTwist` returns to the refined
cocycle, and `Cocycle.isTrivial_refine_iff` descends along `L ⟶ E`. The lift
`exists_quotient_cochain_lift'` is a private copy of the private lemma of the
same content in `FiniteSeparableCocycleKernelReduction`.

## Number fields

`Langlands.GroupScheme.Cocycle.isTrivial_of_isTrivial_map_torus` works over a
number field `F` with a smooth affine group `G`. It needs a smooth surjective
homomorphism `q : G ⟶ D` onto a torus whose kernel is simply connected. It
also needs a torus `P` with a homomorphism `i : P ⟶ G` such that `i ≫ q` is
surjective. Let `ξ` be a cocycle on the algebraic-closure cover
`Spec F̄ ⟶ Spec F`. If `ξ` is trivial at every place of `F` (`LocallyTrivial`)
and `ξ.map q` is trivial, then `ξ` is trivial.

The proof first replaces `ξ` by a cohomologous refinement of a locally
trivial cocycle on a finite Galois cover, by
`Cocycle.exists_finiteGaloisRepresentative`. The image of that cocycle under
`q` is trivial: it is so after refinement to `Spec F̄`, and
`Cocycle.IsTrivial.of_refine_fpqcCover` descends this. The family of tests is
the set of real places `w`, with `pw = algebraBaseMap F (placeCompletion F w)`.
The common-translate assumption comes from `realQuotientPointApproximation`
applied to `i ≫ q`. That result writes each family of real points `cw` of `D`
as `z · (i ≫ q)(xw)` for one rational point `z` and real points `xw` of `P`.
Take `y = z` and `hw = i(xw⁻¹)`. The pullback of `z` is identified by
`baseChangePointsEquiv_baseChangeSectionHom`. The kernel hypothesis comes from
`simplyConnectedRealPlacesInjectivity_of_hasse numberFieldHassePrinciple`.
By that result, two cocycles of a simply connected group on a finite separable
cover are cohomologous once they are cohomologous at every real place. Here it
compares a kernel cocycle with the trivial cocycle. The reduction over a field then makes the finite Galois
representative trivial, and so `ξ` is trivial.

This theorem supplies the trivial-fibre clause of
`Langlands.Stabilization.Elliptic.RegularTorusQuotientStatement`; see
`Langlands.Stabilization.Elliptic.RegularTorusQuotientProof`.
