# Effective descent of smooth groups along DVR extensions from the field case

Module `Langlands.GroupScheme.Descent.DvrSmoothEffectivityOfField`.

`dvrSmoothGroupSchemeDescent_of_fieldDescent hF : DvrSmoothGroupSchemeDescentStatement`. The
hypothesis `hF : FieldSmoothGroupSchemeDescentStatement` (module
`FieldSmoothEffectivityStatement`) is effective descent along field extensions. For fields
`F → F'` in universe `u`, every actual Čech descent datum along `Spec F' ⟶ Spec F` on a smooth,
separated, quasi-compact group scheme over `F'` that is locally of finite type has a solution
with the same four properties. This is the field case of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.5, Theorem 1. The conclusion is the DVR case, the Library statement
`DvrSmoothGroupSchemeDescentStatement` (module `DvrSmoothEffectivityStatement`). This module
takes the field case as a hypothesis. The module `DvrSmoothEffectivityProof` applies it to the
theorem `FieldSmooth.fieldSmoothGroupSchemeDescent` (module `FieldSmoothEffectivityProof`).

Proof. By `dvrSmoothGroupSchemeDescent_of_strictHenselian` (module
`DvrStrictHenselianReduction`), it suffices to treat a faithfully flat extension `R → R'` with
`R'` Henselian with separably closed residue field. Let `G` and `D` be given.

1. `Datum.exists_genericOpenQuotient hF` (module `DvrGenericOpenQuotient`) gives a cartesian
   quotient of the generic fibre of `G` that is smooth, separated, quasi-compact and locally
   of finite type over `R`.
2. `InvariantOpenQuotient.exists_genericAffine_invariantOpen` (module
   `DvrGenericAffineInvariantOpen`) gives an invariant open `X₁` with affine generic fibre,
   containing all fibre generic points.
3. `Datum.exists_fibreDense_invariantOpenQuotient` (module `DvrInvariantQuasiAffineCover`)
   gives an invariant open `W`, dense in every fibre, with a cartesian quotient.
4. The Library's `InvariantOpenQuotient.exists_fibreDense_affineOpen` (module
   `DvrInvariantAffineOpen`) gives an affine open `V ≤ W` with a cartesian quotient that is
   dense in every fibre of `W`, hence of `G`.
5. `InvariantOpenQuotient.exists_invariantCartierComplement` (module
   `DvrGenericCartierComplement`) gives an invariant effective Cartier divisor `Z` with support
   the complement of `V`.
6. The Library's `Datum.equivariantCartierLineBundle` makes `𝒪(Z)` an equivariant line
   bundle. It is ample by the Library theorem `dvrCartierComplementAmple`
   (BLR §6.4, Proposition 2), which needs the strictly Henselian base.
7. The Library's `Datum.exists_fpqcSolution_of_equivariant_ample` (BLR §6.1, Theorem 7)
   gives a solution of `D` that is smooth, separated, locally of finite type and quasi-compact.

The step from the fibre-dense open in step 4 to step 7 follows the Library's
`strictBirationalGroupLawSolutionDescent_of_cartierComplementAmple`.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, Theorem 1 and its
proof, printed pp. 157–162 (PDF pp. 164–169), literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. Steps 1–3 are the reduction
of the general case to condition (a), printed pp. 160–162; steps 4–7 are the proof under
condition (a), printed p. 160.
