# The quotient `Ḡ = G/Z` of an object of `𝓡` in characteristic zero: proof

The module `Langlands.Endoscopy.Rigid.ReductiveQuotientProof` proves
`Langlands.Endoscopy.Rigid.ReductiveQuotientStatement` as
`Langlands.Endoscopy.Rigid.reductiveQuotient`: for `X : ReductiveObject F` with `X.IsValid K`,
`F` of characteristic zero and `K` a separable closure of `F`, the given morphism
`q : G → Ḡ` is an fppf quotient of `G` by the subgroup functor `range z` and a central isogeny.
The mathematical setting (Kaletha 2016, §3.2 and §5.1) and the reason for characteristic zero
are explained in `ReductiveQuotientStatement.md`.

## Exported results

In the namespace `Langlands.Endoscopy.Rigid.ReductiveObject.IsValid`, for `hX : X.IsValid K`:

- `range_kernelι_eq` (`[CharZero F] [IsSepClosure F K]`):
  `SubgroupFunctor.range (kernelι X.q) = SubgroupFunctor.range X.z`;
- `isFppfQuotient`: `RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q`;
- `isCentralIsogeny`: `IsCentralIsogeny X.q`;
- `range_kernelι_eq_of_isLocalInvariant`, `isFppfQuotient_of_isLocalInvariant`,
  `isCentralIsogeny_of_isLocalInvariant`: the same conclusions with `[IsSepClosure F K]` and a
  local invariant `hinv : IsLocalInvariant F K inv` in place of `[CharZero F]`, which
  `IsLocalInvariant.charZero_base` supplies;
- the intermediate results `z_comp_q`, `isClosedSubgroup_z`, `isReduced_kernel`,
  `range_kernelι_le`, `range_z_le`, `flat_surjective_quasiCompact_lfp`, and
  `range_kernelι_eq_of_isAlgClosed`, `isFppfQuotient_of_isAlgClosed`,
  `isCentralIsogeny_of_isAlgClosed`, stated for `[IsAlgClosed K] [CharZero F]` (some need only
  part of these hypotheses).

## Proof

Throughout `K` is algebraically closed: a separable closure of the perfect field `F` is an
algebraic closure (`IsSepClosure.isAlgClosure_of_perfectField`, `IsAlgClosure.isAlgClosed`).
`G` and `Ḡ` are smooth, affine and connected (`IsConnectedReductive`), and `Z` is finite over
`F` (`IsValid.finite`).

1. **`z ≫ q = 1`** (`z_comp_q`). By Cartier's theorem the finite group `Z` is reduced, so two
   morphisms from `Z` to the separated scheme `Ḡ` agree once they agree on `K`-points
   (`hom_ext_of_affinePoints`). For `x ∈ Z(K)`, `z(x)` lies in the image of `Z(K)`, hence in the
   kernel of `q` on `K`-points by `IsValid.ker`.
2. **`z` is a closed subgroup** (`isClosedSubgroup_z`). `z` is a monomorphism (`IsValid.mono`)
   of separated group schemes of finite type over `F`, hence a closed immersion
   (`finiteTypeMonomorphism`).
3. **The kernel of `q` is reduced** (`isReduced_kernel`). The kernel inclusion is a closed
   immersion (`kernelι_isClosedImmersion`, as `Ḡ` is separated), so the kernel is affine and of
   finite type over `F`, and Cartier's theorem (`AffineCartierSmoothProof.isReduced`) applies.
4. **`range (kernelι q) ≤ range z`** (`range_kernelι_le`). Since the kernel is reduced and of
   finite type and `z` is a closed immersion, it suffices that every `K`-point of the kernel
   factors through `z` (`SplitExistence.range_le_of_extPoints`). A `K`-point of the kernel is a
   point `g ∈ G(K)` with `q(g) = 1` (`mem_range_kernelι_iff`), and `IsValid.ker` puts it in the
   image of `Z(K)`.
5. **`range z ≤ range (kernelι q)`** (`range_z_le`): from `z ≫ q = 1` and
   `mem_range_kernelι_iff`.
6. **Flatness, surjectivity, finite presentation** (`flat_surjective_quasiCompact_lfp`).
   `HomImage.exists_image` factors `q = fac ≫ inc` with `inc : D → Ḡ` a closed subgroup and
   `fac` flat, surjective, quasi-compact and locally of finite presentation. Every `K`-point
   `x` of `Ḡ` is `q(g)` for some `g ∈ G(K)` (`IsValid.surjective`), so `x` factors through
   `inc` via `fac(g)`. As `Ḡ` is reduced (Cartier again) and of finite type,
   `SplitExistence.exists_factor_of_extPoints` gives a section `a` with `a ≫ inc = 𝟙`. Then the
   closed immersion `inc` is a split epimorphism and a monomorphism, hence an isomorphism, and
   `q = fac ≫ inc` inherits the four properties.
7. **Fppf quotient and central isogeny.** Steps 4–6 give `IsFppfQuotient (range z) q`. As `Z`
   is finite, `z` a monomorphism with central image (`IsValid.central`) and `q` quasi-compact,
   `RelativeRoot.IsFppfQuotient.isCentralIsogeny_of_finite_subgroup` shows that `q` is a
   central isogeny.

No hypothesis beyond `X.IsValid K`, `CharZero F` and `IsSepClosure F K` is used; in particular
no smoothness of the kernel, exactness, flatness, isogeny or properness hypothesis is assumed.
