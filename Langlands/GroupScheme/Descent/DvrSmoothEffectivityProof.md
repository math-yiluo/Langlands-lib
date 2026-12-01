# Effective descent of smooth group schemes along faithfully flat DVR extensions: proof

The module `Langlands.GroupScheme.Descent.DvrSmoothEffectivityProof` proves the proposition
`Langlands.GroupScheme.Descent.DvrSmoothGroupSchemeDescentStatement` (module
`DvrSmoothEffectivityStatement`) as the theorem `dvrSmoothGroupSchemeDescent`. Let `R → R'` be a
faithfully flat extension of discrete valuation rings in one universe. Then every actual Čech
descent datum along `Spec R' ⟶ Spec R` on a smooth, separated `R'`-group scheme of finite type
has a solution. The descended `R`-group scheme is smooth, separated, locally of finite type and
quasi-compact over `R`.

This is the group case of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5,
Theorem 1, printed p. 157, proved on printed pp. 159–162 (PDF pp. 166–169; literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, file SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`).

## Proof

The theorem is `dvrSmoothGroupSchemeDescent_of_fieldDescent` (module
`DvrSmoothEffectivityOfField`) applied to the field case,
`FieldSmooth.fieldSmoothGroupSchemeDescent : FieldSmoothGroupSchemeDescentStatement` (module
`FieldSmoothEffectivityProof`). The page `DvrSmoothEffectivityOfField.md` describes the
argument step by step. In outline:

1. Reduction to a strictly Henselian upper ring (`dvrSmoothGroupSchemeDescent_of_strictHenselian`,
   module `DvrStrictHenselianReduction`). The Library's
   `separableStrictHenselianDvrExtension` gives a faithfully flat extension `R' → R''` of
   discrete valuation rings with `R''` Henselian with separably closed residue field. The
   datum refined along `Spec R'' ⟶ Spec R'` lives over `Spec R'' ⟶ Spec R`. A solution of it
   gives a solution of the original datum by descent of morphisms along the fpqc cover
   `Spec R'' ⟶ Spec R` (module `FpqcReverseRefinement`). BLR work over `R'` directly; this
   reduction lets the later steps use results that need a strictly Henselian base.
2. The generic fibre. The field case applied along `Spec K' ⟶ Spec K` for the fraction fields
   gives a cartesian quotient of the generic fibre (module `DvrGenericOpenQuotient`).
3. An invariant open with affine generic fibre that contains every generic point of every
   fibre (module `DvrGenericAffineInvariantOpen`).
4. A fibre-dense invariant open with a cartesian quotient. It is glued from invariant
   quasi-affine opens. These come from the unramified locus of the affinization
   (modules `UnramifiedLocus`, `DvrAffinizationUnramifiedLocus` and
   `DvrInvariantQuasiAffineCover`).
5. An affine fibre-dense open `V` with a cartesian quotient (the Library's
   `InvariantOpenQuotient.exists_fibreDense_affineOpen`). Then an invariant effective Cartier
   divisor with support the complement of `V` (module `DvrGenericCartierComplement`).
6. The line bundle of this divisor is equivariant and ample, by the Library's
   `dvrCartierComplementAmple` (BLR §6.4, Proposition 2). Effective descent with an ample
   equivariant line bundle (BLR §6.1, Theorem 7, the Library's
   `Datum.exists_fpqcSolution_of_equivariant_ample`) gives the solution and its four
   properties.

Besides the reduction in step 1, the Lean route differs from BLR in step 4. It uses the
unramified locus of the morphism to the affinization in place of BLR's quasi-finite locus (see
`DvrAffinizationUnramifiedLocus.md`). Step 5 follows BLR's construction under condition (a)
(printed p. 160, PDF p. 167): choose an effective divisor on the descended generic fibre with
support the complement of the image of `V`, pull it back to the generic fibre of `G`, and take
the schematic closure. This construction applies to arbitrary extensions of the fraction
fields. The Library's `Datum.exists_invariantCartierComplement` takes the reduced complement
of `V` instead, and assumes the extension of fraction fields separable to guarantee that it
is invariant.
