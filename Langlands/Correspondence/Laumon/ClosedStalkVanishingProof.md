# Proof of vanishing on an open from the closed stalks

Module `Langlands.Correspondence.Laumon.ClosedStalkVanishingProof`. The theorem
`closedStalkVanishing` proves `ClosedStalkVanishingStatement` (module
`Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`), at its universe parameter: let
`k` be a finite field, `ℓ` a prime different from the characteristic of `k`, `X` a `k`-scheme
(an object of `Over (Spec k)`) that is locally of finite type, separated and quasi-compact, `K`
an object of `Dᵇc(X)⟦ℚ̄_ℓ⟧`, `i` an integer and `U` an open of `X`. If
`stalkDimension k ℓ X K i z = 0` for every closed point `z ∈ X.left.finitePoints` lying in `U`,
then the restriction `(U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)` of the `i`-th
cohomology sheaf `𝓗ⁱK` to `U` is zero. (`X.left.finitePoints` is the set of points with finite
residue field; for a scheme locally of finite type over a finite field these are its closed
points.)

Here `stalkDimension k ℓ X K i z` (module `Langlands.Correspondence.Laumon.EulerPoincare`) is the
dimension of the geometric stalk at `z` of the `i`-th cohomology sheaf
`H = (WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)` of the Weil realization
of `K`, a Weil sheaf on `X`. This is the fact used without comment in the proof of Laumon's
Lemme (2.2.1.1) (G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil, Publ. Math. IHÉS 65 (1987), (2.2.1), p. 155): a constructible sheaf whose
stalks vanish at the closed points of an open vanishes on that open.

## Proof

1. **The Weil side.** By `stalkDimension_eq_zero_iff` (module
   `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms`), the hypothesis says that no
   closed point of `X` lying in `U` is in the support `WeilSheaf.support H` of `H` (the closed
   points with nonzero geometric stalk). A closed point `y` of the open subscheme `U` maps to
   the closed point `U.ι y` of `X` (weil-conjectures'
   `AlgebraicGeometry.Scheme.Hom.map_mem_finitePoints`), which lies in `U`. The scheme `U` is
   locally of finite type over `k` through `U.ι ≫ X.hom`, an open immersion followed by a
   morphism locally of finite type. Hence the Weil pullback
   `(U.ι)^* H = (WeilSheaf.upperStar U.ι).obj H` is zero by weil-conjectures'
   `AlgebraicGeometry.WeilSheaf.isZero_upperStar_of_forall_notMem_support` (module
   `WeilConjectures.WeilSheaf.SupportUpperStar`): a Weil sheaf on a scheme locally of finite
   type over `k` whose closed points all map outside the support of `H` has zero pullback,
   because its own stalks at closed points vanish and these detect zero Weil sheaves.
2. **Back to `𝓗ⁱK`.** `isZero_restrict_curveCohomologySheaf_iff` (module
   `Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing`) says that `(U.ι)^* H` is zero
   if and only if `(U.ι)^* 𝓗ⁱK` is zero: the underlying sheaf of `(U.ι)^* H` is the pullback of
   `(U.ι)^* 𝓗ⁱK` to the geometric fibre `U_k̄`, and pullback to the geometric fibre detects zero
   `ℓ`-adic sheaves. Its forward direction gives the conclusion.

The proof does not need `U` to be quasi-compact or separated over `k`; only that `U` is locally
of finite type over `k` enters, through step 1. It uses no statement of the Library without
proof.

## Axioms

`#print axioms closedStalkVanishing` reports `[propext, Classical.choice, Quot.sound]`. Since
`#print axioms` collects the axioms of everything a declaration uses, the same holds for
`stalkDimension_eq_zero_iff`, `isZero_restrict_curveCohomologySheaf_iff` and weil-conjectures'
`AlgebraicGeometry.WeilSheaf.isZero_upperStar_of_forall_notMem_support` (at weil-conjectures
commit `a25955cde4f85f67bef3149a6efc3efe20c22132`). The declarations behind
`isZero_restrict_curveCohomologySheaf_iff` are listed in `CohomologySheafWeilVanishing.md`.
