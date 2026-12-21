# The unramified cocycle attached to a Kummer point

Notation as in the module `TameKummerNorm`: `F` is a nonarchimedean local field with
separable closure `Ω`, `B` a tame frame with roots `ϖ_n` of the uniformizer `ϖ`,
`E_n = F(μ_n, ϖ_n)` the Kummer field, `H = Gal(E_n/F(μ_n))`, `T` an `F`-torus split
over `E_n`, `x` a cocharacter of `T_{E_n}`, and `φ_χ(g) = g(ϖ_n) ^ ⟨χ, g x⟩` for a
character `χ` of `T_Ω` and `g ∈ Gal(E_n/F)`.

The module builds a locally constant cocycle of `Gal(Ω/F)` with values in `T(Ω)` that is
trivial on inertia and represents a prescribed class. This is the unramified
representative of Waldspurger, *Endoscopie et changement de caractéristique*, §1.8
(cocycles trivial on inertia chosen through reductions). The construction combines the
Kummer point of the module `TameUnramifiedPoint`, the norm computation of the module
`TameKummerNorm`, and two Library results: the parametrization of unramified cocycles by
their value at a Frobenius lift (`Ngo.Counting.cyclicCocycle`) and the arithmetic
Frobenius evaluation of the cup-normalized class map
(`ArithmeticComparison.arithmeticTorusClass`).

## Results

- `TameFrame.mem_separableInertia_of_fixes`: an automorphism of `Ω` fixing the tame
  field of `B` lies in the inertia group. The tame field contains the maximal
  unramified extension, whose fixing group is the inertia group
  (`fixingSubgroup_inertiaFixedField`).
- `TameFrame.geometricValue_smul_kummer`: if `χ(a) = ∏_{r ∈ H} φ_χ(r)` for every `χ`,
  then for every `σ ∈ Gal(Ω/F)`
  `χ(σ a) = ∏_{r ∈ H} φ_χ(σ|_{E_n} · r)`.
  Proof: `χ(σ a) = σ((σ⁻¹χ)(a))` (module `TameCharacterValue`), then
  `TameFrame.kummerFactor_galois`.
- `TameFrame.mem_fixedGroup_kummer`: such a point `a` is fixed by inertia. For `i` in
  inertia, `i|_{E_n}` lies in `H` (inertia fixes `μ_n`), so left multiplication by
  `i|_{E_n}` permutes `H` and `χ(i a) = χ(a)` for all `χ`. Since `T` is split over `Ω`,
  points are determined by their character values (`eq_of_geometricValue`).
- `TameFrame.exists_tameCocycle` (main result): suppose the class of `x` in the Galois
  coinvariants `X_*(T)_Γ` is torsion, and let `Fr ∈ Gal(Ω/F)` induce the arithmetic
  Frobenius on the residue field and fix `ϖ_n`. Then there are a point `a ∈ T(Ω)` and a
  locally constant cocycle `z : Gal(Ω/F) → T(Ω)` with
  - `χ(a) = ∏_{r ∈ H} φ_χ(r)` for every `χ`;
  - `z(i) = 1` for every `i` in inertia;
  - `z(Fr) = a`;
  - `N_{f n}(a) = 1`, where `f` is the order of `Fr|_{E_n}` and `N_m` is the Frobenius
    norm `Fr^{m-1}(a) ⋯ Fr(a) a`;
  - for every cup-normalized class map `d` (`IsTorusClassMap`), `d([z])` is the class of
    `x` in `X_*(T)_Γ`.

## Proof of the main result

The Kummer point (`TameFrame.exists_kummerPoint`) is a point `t ∈ T(F^ur)` whose image
`a` in `T(Ω)` has character values `∏_{r ∈ H} φ_χ(r)`. Its Kottwitz image is the inertia
projection of a cocharacter `y'` whose class in `X_*(T)_Γ` equals that of `x`.

Since the class of `x` is torsion, `∑_{g} ⟨χ, g x⟩ = 0` for every `χ`
(`sum_latticePairing_eq_zero`). Hence `N_{f n}(a) = 1` (`TameFrame.frobeniusNorm_eq_one`).
`Fr` is a Frobenius lift in the sense of `Ngo.Counting.IsFrobeniusLift`
(`isFrobeniusLift_of_arithmetic`), `a` is fixed by inertia (`mem_fixedGroup_kummer`), and
the orbit maps of `Gal(Ω/F)` on `T(Ω)` are locally constant
(`pointOrbit_locallyConstant`, using that a torus is affine and smooth). So
`cyclicCocycle` gives a locally constant cocycle `z`, trivial on inertia, with `z(Fr) = a`.

Finally apply `arithmeticTorusClass` with `b = 1`. The modified cocycle at `Fr` is
`1⁻¹ · z(Fr) · Fr(1) = a`, which is the image of `t`, and the Kottwitz image of `t` is
the inertia projection of `y'`. So `HasUnramifiedValue` holds for `(t, y')`, and every
cup-normalized class map sends `[z]` to the class of `y'`, which is the class of `x`.
