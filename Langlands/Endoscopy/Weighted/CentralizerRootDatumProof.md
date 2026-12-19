# The relative root datum of the connected centralizer

`Langlands.Endoscopy.Weighted.centralizerRootDatum` proves
[`CentralizerRootDatumStatement`](CentralizerArrangementInputs.md) (Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3, p. 142). Take a prime-to-`p`
point `P` with connected centralizer `D = P.D`, a model `C` in good position, a Levi subgroup
`L : CentralizerLevi C` (a Levi factor `l : R ⟶ Q` of a parabolic `p : Q ⟶ D`, with
`rM : R ⟶ M`), and a torus `L' : LeviTorusData i' m T.δ.hom T.leviAction` of `M̃`. The theorem
produces:

- a maximal split torus `t : A₀ ⟶ D` (so `Mono t.hom.hom.left`, and `t ≫ P.incl` is a
  monomorphism too) with finitely many relative roots and reflection data;
- the split component `iM : A_R ⟶ R` of `R` as a
  `LeviTorusData t (l ≫ p) (𝟙 D) (MulEquiv.refl _)`;
- a homomorphism `A_M̃ ⟶ A_R` whose composite with `iM ≫ rM` is `L'.fM`;
- a point `h₀` with `𝔞_R = rootFlat t h₀`.

## Auxiliary results

- `commute_of_comp_mono`: points whose images under a homomorphism that is a monomorphism of
  schemes commute already commute.
- `LeviTorusData.commute_comp`: the torus of a `LeviTorusData` for `m : M ⟶ G` commutes with
  `M` in `G`.
- `LeviTorusData.comp_innerIso`: conjugation by a rational point of `M` fixes that torus.
- [`CentralizerPoint.mono_incl`](CentralizerInclusion.md), used here as an instance:
  `D ⟶ G` is a monomorphism.
- `CentralizerPoint.exists_lift_of_comp_adjoint`: a homomorphism with connected source that
  is fixed by `Ad(η)` factors through `D`.
- `LeviTorusData.exists_lift_centralizer`: the torus `A_M̃` factors through `D`.

## Proof

*The torus `A₀`.* `CentralizerModel.isConnectedReductive` makes `D` connected reductive.
`isParabolicSubgroup_of_relative` makes `p` parabolic, so `l ≫ p` is a closed subgroup. By
`exists_cocharacter_of_relative`, `R` is the centralizer of a cocharacter `ψ` of `D`. Then
`cocharacterMaximalSplitTorus` writes `ψ = c₀ ≫ t` for a maximal split torus `t : A₀ ⟶ D`.
The relative roots of `t` are finite (`IsSplitTorus.finite_relativeRoots`), and
`relativeRootReflectionExistence` gives the reflection data.

*The torus `A_R`.* `leviSplitComponentStatement`, applied to the centralizer `R` of `c₀ ≫ t`
and to a split component of `D` (`splitComponentStatement`), shows that `R` is connected
reductive. It also gives a split component `iM : A_R ⟶ R` and `g : A_R ⟶ A₀` with
`g ≫ t = iM ≫ l ≫ p`.

The centralizer of `A_R` in `D` is `R`. Since `A_R` is central in `R`, `R` centralizes it
(`commute_of_mem_center`). Conversely, `ψ` lies in its own centralizer `R`
(`range_le_centralizer`), so it lifts to a cocharacter `ψ_R` of `R`. This lift is central
(`isCentral_of_range_le_centralizer`), so its image is a central split subtorus
(`IsSplitTorus.exists_factor_isSplitSubtorus'`). That subtorus factors through the split
component `A_R` (`IsSplitComponent.lift`). Hence `ψ` factors through `A_R`, and the
centralizer of `A_R` lies in that of `ψ`, which is `R` (`torusCentralizer_le_dynamicCentralizer`).

The `θ` of this `LeviTorusData` is the identity, so its fixed characters are all rational
characters of `R`. Injectivity and finite index of their restriction to `A_R` are
`characterRestriction`, with `AddSubgroup.nsmul_index_mem` for the multiple.

*The map `A_M̃ ⟶ A_R`.* The torus `A_M̃` is fixed by `δ` (`L'.fixed`). It commutes with the
rational points of `M`, so conjugation by `x` fixes it (`LeviTorusData.comp_innerIso`). Hence
it is fixed by `Ad(η)`, and being connected it factors through `D`
(`LeviTorusData.exists_lift_centralizer`). In `G` it commutes with `M ⊇ T*`
(`LeviTorusData.commute_comp`), so it centralizes `T*` in `D`. By `maximalTorusCentralizer` it
therefore lies in `T* ⊆ R` (`L.torus`). It is central in `R` because `R` maps into `M`
(`L.inLevi`). Its image in `R` is then a central split subtorus that factors through `A_R`, as
above. The compatibility with `L'.fM` follows by cancelling the monomorphism `m`.

*The flat.* `A₀` centralizes `c₀ ≫ t`, so `t` lifts to `s : A₀ ⟶ R`. Then `g ≫ s = iM`,
after cancelling `l ≫ p`. `IsSplitComponent.range_cocharacterMapReal_eq_relativeCentralDirections`
(with `rootAnnihilatorCentrality`) identifies `𝔞_R` with the common kernel of the relative
roots of `s`. As in `leviSplitComponentRootDatum`, `roots_subset_comp` and
`root_restrict_eq_zero_of_isCentral` turn this into the common kernel of the set `Φ₀` of
relative roots of `t` that vanish on `𝔞_R`.

Each of the finitely many relative roots of `t` outside `Φ₀` is a linear form that is nonzero
on `𝔞_R`. By `Module.Dual.exists_forall_mem_ne_zero_of_forall_exists`, some `h₀ ∈ 𝔞_R` lies in
none of their kernels. The relative roots of `t` vanishing at `h₀` are then exactly `Φ₀`, so
`rootFlat t h₀ = 𝔞_R`.

## Sources

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3,
p. 142 (the connected reductive group `D`, its Levi subgroup `R` with `T* ⊆ R ⊆ M_η`, and
`A_M̃ ⊆ A_R`).
