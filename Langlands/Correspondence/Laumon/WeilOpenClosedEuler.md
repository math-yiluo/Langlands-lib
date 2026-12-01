# Localization of the compact-support Euler characteristic of a Weil complex

The module `Langlands.Correspondence.Laumon.WeilOpenClosedEuler` splits the compact-support Euler
characteristic `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic` (from
[`WeilCompactEuler`](WeilCompactEuler.md)) along an open subscheme and its closed complement.
It then computes the closed part when that complement is finite. Throughout, `k₀` is a finite
field, `l ≠ char k₀` is a prime, and all schemes are separated, of finite type and quasi-compact
over `Spec k₀`.

## Results

All results are in `AlgebraicGeometry.WeilComplex`.

- `compactEulerCharacteristic_openClosed`. Let `j : U ↪ X` be an open immersion and `i : Z ↪ X` a
  closed immersion over `k₀` with `range i = (range j)ᶜ`. For a Weil complex `K` on `X`,
  `χ_c(X_k̄, K) = χ_c(U_k̄, j^*K) + χ_c(Z_k̄, i^*K)`.
  `exists_distTriang_derivedLowerShriek_structure_openClosed` gives a distinguished triangle
  `Ra_{U!} j^*K → Ra_{X!} K → Ra_{Z!} i^*K →` on `Spec k₀`. The formula is
  `cohomologyEulerCharacteristic_of_distTriang` for that triangle.
- `compactEulerCharacteristic_eq_finsum_finitePoints`. Let `Z` also be locally quasi-finite over
  `k₀`, and let `M` be a Weil complex on `Z`. Then
  `χ_c(Z_k̄, M) = Σ_z deg(z) · Σ_i (-1)^i dim (𝓗^i M)_z̄`, summed over `Z.finitePoints`, where
  `deg(z)` is `degreeOver` of the structure morphism. The proof applies
  `degreeOver_mul_stalkEuler_derivedLowerShriek` (from
  [`QuasiFiniteLowerShriekRanks`](QuasiFiniteLowerShriekRanks.md)) to the structure morphism
  `Z → Spec k₀` at the point `specFinitePoint` of `Spec k₀`. That point has degree one
  (`degreeOver_specFinitePoint`). `finrank_stalk_spec` shows that the stalk of a Weil sheaf `G` on
  `Spec k₀` at that point has the same dimension as its global sections `G.globalSections`, which
  are the sections `Γ((Spec k₀)_{k̄₀}, G)` on the geometric fibre
  `(Spec k₀)_{k̄₀} = Spec k₀ ×_{Spec k₀} Spec k̄₀`. Its proof: the geometric point
  `s : Spec k̄₀ → (Spec k₀)_{k̄₀}` over the point of `Spec k₀`
  (`geometricFiberPointOfFinitePoint`) is an isomorphism, because its composite with the
  projection `(Spec k₀)_{k̄₀} → Spec k̄₀`, itself an isomorphism, is the identity. So the
  restriction `Γ((Spec k₀)_{k̄₀}, G) → Γ(Spec k̄₀, s^* G) = G_s` (`globalSectionsToStalkObj`) is
  an isomorphism. Hence `cohomologyEulerCharacteristic_eq_finsum_stalk` holds.
- `compactEulerCharacteristic_eq_add_finsum_compl`. Let `j : U ↪ X` be an open immersion over
  `k₀` whose complement `(range j)ᶜ` is finite, and let `K` be a Weil complex on `X`. Then

  `χ_c(X_k̄, K) = χ_c(U_k̄, j^*K) + Σ_{x ∉ U} deg(x) · Σ_i (-1)^i dim (𝓗^i K)_x̄`,

  summed over the points of `X.finitePoints` outside the range of `j`. The proof takes for `Z`
  the reduced closed subscheme on `X ∖ U` (`Scheme.IdealSheafData.vanishingIdeal`, with
  `subschemeι`). `Z` is finite, hence locally quasi-finite over `k₀`. The two results above then
  apply. The closed points of `Z` correspond to the closed points of `X` outside `U`: the residue
  field maps of a closed immersion are isomorphisms (`Scheme.Hom.isIso_residueFieldMap`), and
  degrees are preserved (`Scheme.Hom.degreeOver_comp_of_isIso`). The stalks of `i^*(𝓗^n K)` are
  those of `𝓗^n K` (`homologySheafUpperStarIso` and `WeilSheaf.nonempty_equiv_stalk_upperStar`).

The module removes the instance `WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as
the modules defining Weil complexes do.

## Sources

- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`. Used: §3, printed
  p. 133, the exact sequence of cohomology relative to a closed subset; §4, printed p. 136,
  additivity together with the case of sheaves concentrated at finitely many points.

Raynaud's sequence uses ordinary cohomology on `U` and the groups `H^i_x` with support in the
removed points. The triangle used here is its compact-support analogue: compactly supported
cohomology of `j^*K` on `U`, of `K` on `X`, and of `i^*K` on the closed complement `Z`. It comes
from the open–closed triangle of compactly supported direct images of Weil complexes
(`exists_distTriang_derivedLowerShriek_structure_openClosed`).
