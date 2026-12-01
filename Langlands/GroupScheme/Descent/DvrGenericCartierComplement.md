# Invariant Cartier complements from the quotient of the generic fibre

Module `Langlands.GroupScheme.Descent.DvrGenericCartierComplement`.

`InvariantOpenQuotient.exists_invariantCartierComplement`: let `R → R'` be a faithfully flat
extension of discrete valuation rings and `G` a smooth, separated, quasi-compact group scheme
locally of finite type over `R'`. Let `D` be an actual Čech datum along `Spec R' ⟶ Spec R`, and
`QU` an `InvariantOpenQuotient D (genericPart G)` whose structure morphism to `Spec R` is
smooth, quasi-compact and separated. Let `V` be an affine open of `G` that is dense in every
fibre and has an `InvariantOpenQuotient D V`. Then there is an effective Cartier divisor `Z` on
`G` whose support is the complement of `V` and whose ideal has equal pullbacks along
`D.source` and `D.target`.

No separability of the fraction field extension is assumed. The Library's
`Datum.exists_invariantCartierComplement` (module `DvrInvariantCartierComplement`) takes the
reduced complement of `V` and assumes `Algebra.IsSeparable K K'` to guarantee that it is
invariant; for an inseparable extension this invariance can fail. Here the divisor is chosen
on the quotient of the generic fibre, pulled back to the generic fibre of `G`, and closed
schematically, following BLR (see the provenance below).

Proof.

1. *The image of `V` in the generic quotient.* The quotient of `V` is affine, by the Library's
   `FaithfullyFlatAffineDescent.isAffine_of_isPullback`. Let `E` be its generic part, the
   inverse image of the generic open of `Spec R`, which is affine. The Library's
   `InvariantOpenQuotient.restrictOpen` gives a quotient `P` of the open of `V` lying over `E`.
   By `specAlgebraMap_eq_closedPoint_iff`, this open is `V ⊓ genericPart G`. The transition map
   `P.map QU` is an open immersion, and its range `V_K` is affine. For a point `y` of the
   generic open, `QU.proj y ∈ V_K` exactly when `y ∈ V`: one direction is the Library's
   `InvariantOpenQuotient.mem_of_proj_eq`, the other is `InvariantOpenQuotient.proj_map`.
2. *Density.* Every point of the quotient is `QU.proj y` for some `y`. A same-fibre generization
   of `y` in `V` lies in the generic open and maps into `V_K`, so `V_K` is dense.
3. *The divisor downstairs.* The quotient is noetherian and separated. Its stalks are factorial
   domains because it is smooth over the DVR `R` (`SmoothDvrCodimensionOneOpen.isDomain_stalk`,
   `factorial_stalk`). The Library's `denseAffineComplement_isEffectiveCartierIdeal` makes the
   vanishing ideal `Z_K` of the complement of `V_K` effective Cartier.
4. *Pullback and closure.* The pullback of `Z_K` along the flat projection `QU.proj` is
   effective Cartier: local equations pull back along flat maps
   (`RelativeEffectiveCartierLocus.hasLocalEquation_comap`). Its schematic closure along the
   quasi-compact open immersion of the generic open is effective Cartier by the Library's
   `IsEffectiveCartierIdeal.map_openImmersion`, since all stalks of `G` are factorial. This
   closure is the Library's `QU.closureIdeal Z_K`, invariant by `closureIdeal_invariant`.
5. *Support.* The support is the closure of the points of the generic open outside `V`
   (`Scheme.IdealSheafData.support_map`, `support_comap`, and step 1). It lies in the closed set
   `Vᶜ`. Conversely, by the Library's `SmoothDvrPrincipalOpen.exists_generic_generization_not_mem`,
   every point outside `V` has a generization in the generic fibre outside `V`.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of Theorem 1
under condition (a), printed p. 160 (PDF p. 167): "choose an effective divisor `D_K` on `X_K`
with support `X_K − U_K` [...] and define `D'` as the schematic closure of the pull-back of
`D_K` to `X'_K'`." Literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. The existence of `D_K`
(the source cites EGA IV 21.12.7) is supplied by the factorial-stalk criterion for complements
of dense affine opens.
