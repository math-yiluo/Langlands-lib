# Dynamic subgroups of lifts of cocharacters to a simply connected cover

This module shows that a cocharacter of a connected reductive group lifts, up
to a positive power and a central factor, to a central isogenous cover of its
derived group without changing its dynamic centralizer or its dynamic
unipotent subgroup. For the simply connected cover, the lift can be taken in
the preimage of the centralizer.

The dynamic subgroups are those of the dynamic method (B. Conrad, *Reductive
group schemes*, 2014, §2.1 and §4.1): for a cocharacter
\(\lambda : \mathbb G_m \to G\), `Dynamic.centralizer λ` is the centralizer
\(Z_G(\lambda)\) and `Dynamic.unipotent λ` is the subgroup \(U_G(\lambda)\) of
points \(g\) with \(\lambda(t)\,g\,\lambda(t)^{-1}\to 1\) as \(t\to 0\). The
results are used for the preimages of Levi subgroups in the simply connected
cover of the derived group (J.-L. Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §1.3 and §4.4).

## Results

In namespace `Langlands.GroupScheme.Dynamic`, over any base scheme `S`, for
two cocharacters `χ`, `ψ` of `G` with `ψ = c · χ` pointwise, where `c` takes
values in the center of `G`:

- `orbit_eq_of_hom_eq_mul_central`: `χ` and `ψ` have the same conjugation
  orbit maps;
- `centralizer_eq_of_hom_eq_mul_central`: `Dynamic.centralizer ψ =
  Dynamic.centralizer χ`;
- `unipotent_eq_of_hom_eq_mul_central`: `Dynamic.unipotent ψ =
  Dynamic.unipotent χ`.

In namespace `Langlands.GroupScheme.CoverPreimage`, over a field `k`:

- `multiplication_gm_eq_groupHom'`: multiplication by `n` on
  \(\mathbb G_m\) is the `n`-th power homomorphism `Gm.powerHom`.
- `unipotent_multiplication_comp`: for an affine `G` and `n > 0`, precomposing
  a cocharacter `χ` with multiplication by `n` does not change
  `Dynamic.unipotent χ`.
- `centralizer_multiplication_comp`: for `n > 0`, precomposing `χ` with
  multiplication by `n` does not change `Dynamic.centralizer χ`.
- `exists_cover_cocharacter_dynamic`: let `G` be affine, `d : D ⟶ G` a
  monomorphism, `π : C ⟶ D` a central isogeny, and `i : Z ⟶ G` central, such
  that the central product \(Z\times D\to G\) is a central fppf cover. Then
  every cocharacter `χ` of `G` has a cocharacter `Ψ` of `C` with
  `Dynamic.centralizer (Ψ ≫ π ≫ d) = Dynamic.centralizer χ` and
  `Dynamic.unipotent (Ψ ≫ π ≫ d) = Dynamic.unipotent χ`.
- `exists_cover_cocharacter_dynamic_of_isConnectedReductive`: the same
  conclusion when `G` is connected reductive, `d` is its derived subgroup
  (`IsDerivedSubgroup d`) and `π` is a central isogeny.
- `exists_preimage_cocharacter`: let `π : C ⟶ D` and `d : D ⟶ G` exhibit `C`
  as the simply connected cover of the derived group of `G`
  (`IsSimplyConnectedDerivedCover d π`), let `χ` be a cocharacter of `G` whose
  centralizer is represented by `r : R ⟶ G`, and let `rs : R_sc ⟶ C`
  represent the preimage of `R` under `π ≫ d`. Then there is a cocharacter
  `ν` of `R_sc` such that the centralizer of `ν ≫ rs` in `C` is represented by
  `rs`, and `Dynamic.unipotent (ν ≫ rs ≫ π ≫ d) = Dynamic.unipotent χ`.

## Proofs

- The central-factor lemmas: conjugation by `c(t) · χ(t)` equals conjugation by
  `χ(t)` because `c(t)` is central, so the orbit maps agree, and the dynamic
  centralizer and unipotent subgroup, defined from the orbit maps, agree.
- The power lemmas: for the centralizer, `torusCentralizer_gm_eq_dynamicCentralizer`
  turns it into the torus centralizer, which is unchanged by positive powers
  (`torusCentralizer_multiplication_comp`); for the unipotent subgroup,
  `Dynamic.unipotent_precomp_power` (invariance under positive powers of the
  cocharacter) is applied after identifying multiplication by `n` with
  `Gm.powerHom`.
- `exists_cover_cocharacter_dynamic`: the central product \(Z\times D\to G\)
  has finite exponent kernel, so some power of `χ` lifts to a cocharacter `Φ`
  of \(Z\times D\) (`CentralPowerLift.exists_comp_eq_multiplication_comp`).
  Its `D`-component `ΦD` lifts after a further power to a cocharacter `Ψ` of
  `C` through the central isogeny `π` (`IsCentralIsogeny.exists_comp_eq_multiplication_comp`).
  Then `Ψ ≫ π ≫ d` is a positive power of `ΦD ≫ d`, which differs from the
  image of `Φ` in `G` by the central factor \((\Phi_Z\circ i)^{-1}\), and the
  image of `Φ` is a positive power of `χ`. The central-factor and power lemmas
  give the two equalities.
- `exists_cover_cocharacter_dynamic_of_isConnectedReductive`: the Library's
  `reductiveCentralDerivedProduct` gives a central torus `Z` and a derived
  subgroup `D₀` whose central product is epimorphic onto `G`; `D₀` is
  identified with `D`, and `isCentralFppfCover_centralProduct` makes the
  central product a central fppf cover.
- `exists_preimage_cocharacter`: take `Ψ` from the previous result. Since `π`
  is a central isogeny, the centralizer of `Ψ` in `C` is the preimage of the
  centralizer of `Ψ ≫ π` in `D` (`IsCentralIsogeny.torusCentralizer_comap`),
  hence of the centralizer of `χ`, which is the range of `r`; so it is the
  preimage of `R`, represented by `rs`. The image of `Ψ` lies in its own
  centralizer (`Dynamic.range_le_centralizer`), so `Ψ = ν ≫ rs` for a
  cocharacter `ν` of `R_sc` (`IsRepresentedBy.exists_comp_eq`), which has the
  two required properties.
