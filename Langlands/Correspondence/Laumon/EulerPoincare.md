# Local terms and the Grothendieck–Ogg–Shafarevich formula on curves over a finite field

Module `Langlands.Correspondence.Laumon.EulerPoincare`, namespace `Langlands.Henniart.Laumon`.
For a constructible `ℓ`-adic complex `K` on a smooth curve over a finite field `k`, the module
defines Laumon's local terms (Laumon 1987, (2.2.1)): the generic rank `r(K)`, and at a closed
point `z` the stalk rank `r_z(K)`, the Swan term `s_z(K)` and the total conductor
`a_z(K) = r(K) + s_z(K) − r_z(K)`. It also defines the compact-support Euler characteristic
`χ_c(X_k̄, K)`. It states seven propositions:

- `LocalTermsStatement`: the local terms are well defined, finitely supported and independent
  of the choices made in their definitions;
- `ZeroExtensionLocalTermsStatement`: the local terms of an extension by zero `j_!F`;
- `CurveConstantEulerCharacteristicStatement`: `χ(X_k̄, Λ) = χ(X_k̄, ℚ̄_ℓ) = 2 − 2g`;
- `CurveAutomorphismLocalTermStatement`: the local terms of an automorphism of a curve are the
  fixed-point multiplicities;
- `FinitePushforwardConductorStatement`: ranks, Swan terms and conductors of a finite
  pushforward;
- `TorsionEulerPoincareStatement`: the Grothendieck–Ogg–Shafarevich formula with finite
  coefficients (Raynaud 1965, Théorème 1);
- `AdicEulerPoincareStatement`: the Grothendieck–Ogg–Shafarevich formula for `ℓ`-adic lisse
  sheaves and for constructible complexes (Laumon (2.2.1.2)).

The file states these propositions and does not prove them. It imports
`Langlands.MathlibBase` (never `Mathlib` whole) and the Library modules
`Langlands.Correspondence.Laumon.BoundaryMonodromy`, `Langlands.Correspondence.Laumon.Slopes`,
`Langlands.Correspondence.Laumon.FourierRealization` and
`Langlands.Correspondence.Laumon.CurveRiemannHurwitz`, through which it uses weil-conjectures.

## Declarations

| Declaration | Kind | Content |
|---|---|---|
| `curveCohomologySheaf ℓ X K i` | `ProEtale.AdicSheaf ℓ X` | the cohomology sheaf `𝓗^i K` |
| `genericGeometricPoint X` | morphism | `Spec K(X)^alg → X` |
| `genericStalk ℓ X F` | `ModuleCat E` | the generic geometric stalk `F_η̄` |
| `genericRank ℓ X K` | `ℤ` | `r(K) = Σ_i (−1)^i dim 𝓗^i(K)_η̄` |
| `PlaceCompletionDatum C W Q` | structure | a completion of the decomposition field at a place `Q` |
| `completionSwan U ℓ F D` | `ℝ` | the Swan conductor of the local monodromy at `Q`, computed with `D` |
| `PointCompletionChoice C z` | structure | affine neighbourhood, place above `z` and completion datum |
| `lissePointSwan C ℓ U F z` | `ℝ` | `sw_z(F)` for a lisse sheaf `F` on an open `U` |
| `sheafSwan C ℓ F z` | `ℝ` | `sw_z(F)` for an `ℓ`-adic sheaf on `C` |
| `localSwanTerm C ℓ K z` | `ℝ` | `s_z(K) = Σ_i (−1)^i sw_z(𝓗^i K)` |
| `lisseComplex ℓ U F` | `Dᵇc(U)⟦E⟧` | a lisse sheaf as a complex in degree `0` |
| `openOver X U`, `openOverHom X U` | `abbrev` | an open of `X` as a `k`-scheme, and its inclusion |
| `stalkDimension k ℓ X K i z` | `ℕ` | `dim (𝓗^i K)_z̄` |
| `stalkRank k ℓ X K z` | `ℤ` | `r_z(K) = Σ_i (−1)^i dim (𝓗^i K)_z̄` |
| `compactCohomologyDimension k ℓ X K n` | `ℕ` | `dim H^n_c(X_k̄, K)` |
| `compactEulerCharacteristic k ℓ X K` | `ℤ` | `χ_c(X_k̄, K)` |
| `totalConductor k ℓ X K z` | `ℝ` | `a_z(K) = r(K) + s_z(K) − r_z(K)` |
| `zeroExtendedLisse k ℓ X U F` | `Dᵇc(X)⟦E⟧` | the extension by zero `j_!F` |
| `lisseRank ℓ Y F` | `ℕ` | the rank of a lisse sheaf |
| `LocalTermsStatement` | `Prop` | the local terms are well defined |
| `ZeroExtensionLocalTermsStatement` | `Prop` | local terms of `j_!F` |
| `constantTorsionSheaf Λ Y` | étale sheaf (`abbrev`) | the constant sheaf `Λ_Y` |
| `torsionCompactCohomology Λ f G i` | `ModuleCat Λ` | `H^i_c(Y_k̄, G)` with finite coefficients |
| `torsionCompactEulerCharacteristic Λ f G` | `ℤ` | `χ_c(Y_k̄, G)` with finite coefficients |
| `CurveConstantEulerCharacteristicStatement` | `Prop` | `χ = 2 − 2g` with constant coefficients |
| `fixedPointStalkMap σ hx` | ring map | `σ^♯ : 𝒪_{C,x} → 𝒪_{C,x}` at a fixed point |
| `fixedPointMultiplicity σ x` | `ℕ∞` | the multiplicity `i_x(σ)` of a fixed point |
| `CurveAutomorphismLocalTermStatement` | `Prop` | local terms of an automorphism |
| `FinitePushforwardConductorStatement` | `Prop` | local terms of a finite pushforward |
| `curveGeometricGenericPoint U` | morphism | `Spec K(C)^sep → U` |
| `torsionGenericRank Λ U F` | `ℕ` | the rank of an étale sheaf of `Λ`-modules |
| `torsionBoundaryModule Λ F Q` | `Action` | the local Galois module at the place `Q` |
| `torsionCompletionSwan Λ F D` | `ℝ` | its Swan conductor, computed with `D` |
| `torsionPointSwan Λ U F z` | `ℝ` | `sw_z(F)` with finite coefficients |
| `TorsionEulerPoincareStatement` | `Prop` | GOS with finite coefficients |
| `AdicEulerPoincareStatement` | `Prop` | GOS, `ℓ`-adic form |

The module also has instances: `openOver X U` inherits local finite type, separatedness and
quasi-compactness from `X`, `U` is then compact and quasi-separated, `openOverHom X U` is an open
immersion, and `HasCompactification` passes from `f : Y → Spec k` to its geometric fibre
`f.geometricFiberToAlgebraicClosure` (by `HasCompactification.pullback_snd`).

## Correspondence with the design note

The four `EulerPoincare` rows of §4.2 of the design note
[Laumon's local Fourier bijection on weil-conjectures](../../../notes/henniart/laumon-local-fourier-weil-conjectures-design.md)
correspond to the declarations as follows.

1. Row `localSwanTerm`, `genericRank`, `stalkRank`, `totalConductor`,
   `compactEulerCharacteristic`: these five definitions, under these names. The row's "boundary
   formula for `j_!`" is `ZeroExtensionLocalTermsStatement`. The finiteness that the
   definitions need (finitely many nonzero terms in each signed sum, finite-dimensional generic
   stalks, finitely many nonzero conductors) and the independence of the choices are not
   assumed: they are asserted by `LocalTermsStatement`. The remaining definitions of the first
   block in the table are auxiliary.
2. Row `CurveConstantEulerCharacteristicStatement`: the statement of that name.
3. Row `CurveAutomorphismLocalTermStatement`, `FinitePushforwardConductorStatement`: the two
   statements of these names, with the auxiliary `fixedPointStalkMap` and
   `fixedPointMultiplicity`. The row also mentions the equivariant Euler characteristic of the
   regular covering, the coefficient step of Raynaud's Lemme 2. The module does not state that
   step separately; it is a step in the proof of `TorsionEulerPoincareStatement`.
4. Row `TorsionEulerPoincareStatement`, `AdicEulerPoincareStatement`: the two statements of
   these names, with the auxiliary torsion definitions. Part 1 of `AdicEulerPoincareStatement` is
   the compact-support version on open curves; part 2 is the formula on the projective curve.

Bridge (b3) of §2 of the design note describes the local term: the Swan term at `z` is the
slope-weighted sum `s(V)` of Laumon (2.1.2.5) of the local representation, signed dimensions and
Swan values are used for complexes, and `a_z = r + s_z − r_z` is weighted by the degree of `z`.
This is the content of `completionSwan`, `localSwanTerm`, `totalConductor` and of the
`deg z` factors in `AdicEulerPoincareStatement`.

## Setting

- **The base field.** `k : Type u` is a finite field (`[Field k] [Fintype k]`), `ℓ` a prime
  (`[Fact ℓ.Prime]`) with `[Fact (ringChar k ≠ ℓ)]`, and `E = PadicAlgCl ℓ`, Mathlib's fixed
  algebraic closure `AlgebraicClosure ℚ_[ℓ]` of `ℚ_ℓ` (`Mathlib.NumberTheory.Padics.Complex`;
  it is not the completion `PadicComplex ℓ = ℂ_ℓ` defined there). This is Laumon's coefficient
  field `ℚ̄_ℓ`, a fixed algebraic closure of `ℚ_ℓ` ((0.1), p. 134), and the field `E` fixed by
  the design note. The complexes of `Dᵇc(X)⟦…⟧` have coefficients in the corresponding
  condensed ring `Profinite.padicAlgClRingObj ℓ` of weil-conjectures (sections over a profinite
  set `S`: continuous maps from `S` to a finite extension of `ℚ_ℓ` inside `E`), which is how
  the arithmetic pro-étale formalism of weil-conjectures takes coefficients in `E`; stalks,
  cohomology groups and their dimensions are taken over `E`.
- **Curves.** A curve is `X : Over (Spec (.of k))` with `[SmoothOfRelativeDimension 1 X.hom]`,
  `[LocallyOfFiniteType X.hom]`, `[IsSeparated X.hom]`, `[QuasiCompact X.hom]` and
  `[IsIntegral X.left]`. Laumon (2.2.1) takes `X` connected and smooth over `k`; a connected
  smooth curve is integral (smooth over a field implies normal, and a connected normal Noetherian
  scheme is integral), so this is Laumon's setting. Local finite type follows from smoothness and
  is listed because the Weil realization needs it as an instance. `X` need not be geometrically
  connected. *Projective* is spelled `IsProper`; for curves the two agree, as explained in
  `CurveRiemannHurwitz.md`.
- **Closed points and degrees.** The closed points are `X.left.finitePoints`, the points with
  finite residue field (weil-conjectures' `AlgebraicGeometry.Scheme.finitePoints`); on a scheme of
  finite type over a finite field these are the closed points. `deg z = [κ(z) : k]` is
  `X.hom.degreeOver z` (`AlgebraicGeometry.Scheme.Hom.degreeOver`).
- **Complexes and sheaves.** Laumon's `D^b_c(X, ℚ̄_ℓ)` is `Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧`,
  weil-conjectures' bounded constructible complexes of condensed `E`-modules on the pro-étale
  site. An `ℓ`-adic sheaf is `ProEtale.AdicSheaf ℓ X`; `ProEtale.IsAdicLisseSheaf` is lissity
  and `ProEtale.LisseSheaf ℓ U` the lisse sheaves on `U`. The pullback along `U.ι` is written
  `(U.ι)^*ᵃ[ℓ]`. With finite coefficients, sheaves are étale sheaves of `Λ`-modules on the small
  étale site, `Sheaf Y.smallEtaleTopology (ModuleCat Λ)`, for a finite field `Λ`.

Two global instances of weil-conjectures are removed in this file with `attribute [-instance]`,
as in `FourierRealization`: the monoidal structure `CategoryTheory.sfbRegularAbMonoidal` and the
derived category instance `WeilConjectures.CompletedCoefficientPushforward.hasDerived`. With them
removed, the instances found are the ones the imported operations are stated with.

## The definitions

### Generic rank

`curveCohomologySheaf ℓ X K i` is the `i`-th homology of `K.obj` in the derived category of
condensed `E`-modules, carried to an `ℓ`-adic sheaf by the inverse of the equivalence
`ProEtale.adicSheafEquivCondensedMod ℓ X`. `genericGeometricPoint X` is
`Spec K(X)^alg → Spec K(X) → X`, with Mathlib's `AlgebraicClosure` of the function field and
`X.fromSpecStalk` at the generic point. `genericStalk ℓ X F` is the stalk of `F` at this
geometric point (`ProEtale.stalkFunctor`), as an `E`-module through
`WeilCoefficients.toModuleCat ℓ`. `genericRank ℓ X K` is the `finsum` over `i : ℤ` of
`(−1)^i · finrank_E (𝓗^i K)_η̄`. The local monodromy below uses the separable closure
`SeparableClosure K(X)`; the stalks of an étale or pro-étale sheaf at `Spec K^alg` and at
`Spec K^sep` agree, because `K^alg / K^sep` is purely inseparable.

Laumon defines `r(K)`, `r_x(K)`, `s_x(K)`, `a_x(K)` "par additivité" from the case of sheaves.
For a bounded complex this means the alternating sum over its cohomology sheaves, which is the
form used here.

### Swan terms

**`PlaceCompletionDatum C W Q`.** For an integral scheme `C`, a nonempty open `W` and an ideal `Q`
of the integral closure of `Γ(C, W)` in `K(C)^sep`, a datum consists of a finite field `κ`, a ring
map `ι₀ : K_Q → κ((t))` with dense image from the decomposition field
`K_Q = placeDecompositionField C W Q` (the fixed field of the stabilizer of `Q`), an extension
`ι : K(C)^sep → κ((t))^sep` of `ι₀`, and a topological group isomorphism
`φ : Gal(κ((t))^sep/κ((t))) ≃ Gal(K(C)^sep/K_Q)` with `ι(φ(σ)(a)) = σ(ι(a))`, such that `ι` maps
the integral closure into the valuation ring of the Library's `closureValuation` and `Q` is the
preimage of its maximal ideal. These are the clauses of the Library's
`Langlands.Henniart.Laumon.PlaceCompletionStatement` that the Swan conductor uses; that
statement asserts such data at every maximal `Q` above a closed point of an affine `W`.

**`completionSwan U ℓ F D`.** For a lisse sheaf `F` on a nonempty open `U`, the Library's
`boundaryMonodromy C U ℓ W F Q` is the monodromy of the pullback of `F` along the punctured
henselian neighbourhood `henselianPoint C U W Q : Spec K_Q → Spec K(C) → U`, a representation of
`Gal(K(C)^sep/K_Q)`. `completionSwan` is the Library's `ladicSwan` of this representation along
`φ⁻¹`: Laumon's `s(V) = Σ_μ μ · dim V_μ` (2.1.2.5) for the slope decomposition defined with the
upper ramification groups of `κ((t))` (`Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup`).
The route through the generic point needs no hypothesis relating `W` and `U`, so the Swan
conductor is defined at points outside `U` as well.

**`PointCompletionChoice C z`.** An affine open `W ∋ z`, a maximal ideal `Q` of the integral
closure of `Γ(C, W)` in `K(C)^sep` lying over the prime of `z` (`IsAffineOpen.primeIdealOf`), and
a `PlaceCompletionDatum C W Q`.

**`lissePointSwan C ℓ U F z`, `sheafSwan C ℓ F z`, `localSwanTerm C ℓ K z`.** `lissePointSwan` is
`completionSwan` for a chosen `PointCompletionChoice C z`, and `0` if there is none.
`sheafSwan` is `lissePointSwan` of the restriction of `F` to a chosen nonempty open on which it
is lisse, and `0` if there is none. `localSwanTerm` is the `finsum` over `i` of
`(−1)^i sw_z(𝓗^i K)`. The choices use `Classical.choice`; `LocalTermsStatement` asserts that the
values do not depend on them and that the choices exist at closed points. At the generic point
no maximal `Q` lies over the zero ideal, so `lissePointSwan` is `0` there.

### Ranks and Euler characteristics in the Weil realization

Ranks at closed points and Euler characteristics are computed in the Library's
`weilRealization k ℓ X : Dᵇc(X)⟦E⟧ ⥤ WeilComplex k ℓ X`, the pullback to the geometric fibre
`X ⊗ k̄` with its Frobenius structure (see `FourierRealization.md`). Its objects carry
finite-dimensional stalks and cohomology by construction (`FrobeniusModule` has a
finite-dimensionality field), so `Module.finrank` is the dimension.

- `stalkDimension k ℓ X K i z` is the dimension of `WeilSheaf.stalk` at `z` of
  `WeilComplex.homologySheaf i` of the realization: the geometric stalk at `z̄`, for weil-conjectures'
  chosen embedding `κ(z) ↪ k̄`. `stalkRank` is `Σ_i (−1)^i` of these.
- `compactCohomologyDimension k ℓ X K n` is the dimension of
  `WeilComplex.compactlySupportedCohomology n` of the realization, `H^n_c(X ⊗ k̄, K)`, and
  `compactEulerCharacteristic` is `Σ_n (−1)^n` of these. For proper `X` this is Laumon's
  `χ(X ⊗ k̄, K)`.
- `totalConductor k ℓ X K z = r(K) + s_z(K) − r_z(K)`, a real number.

### Lisse sheaves and extensions by zero

`lisseComplex ℓ U F` is `F` placed in degree `0`: `DerivedCategory.singleFunctor _ 0` of its
image under `adicSheafEquivCondensedMod`, bounded constructible by
`boundedConstructible_singleFunctor_zero_obj` and the constructibility of lisse sheaves.
`zeroExtendedLisse k ℓ X U F` is `j_!` of it, `boundedConstructibleOpenImmersionLowerShriek` along
`openOverHom X U`. `lisseRank ℓ Y F` is `finrank_E F_η̄`.

### Finite coefficients

`torsionCompactCohomology Λ f G i` is weil-conjectures' étale compactly supported cohomology
`Etale.compactlySupportedCohomology` of the pullback of `G` to the geometric fibre
`Y_k̄ = Y ×_k k̄` (`Etale.upperStar` along `f.geometricFiberProj`), relative to
`f.geometricFiberToAlgebraicClosure : Y_k̄ → Spec k̄`, of `G` placed in degree `0`.
`torsionCompactEulerCharacteristic` is `Σ_i (−1)^i dim_Λ`. `constantTorsionSheaf Λ Y` is
Mathlib's `constantSheaf` of `Λ` on the small étale site.

`torsionGenericRank Λ U F` is `dim_Λ` of the fibre of `F` at the geometric generic point
`curveGeometricGenericPoint U : Spec K(C)^sep → U` (Mathlib's `Scheme.pointSmallEtale` and
`GrothendieckTopology.Point.sheafFiber`). `torsionBoundaryModule Λ F Q` is the fibre of the
pullback of `F` along `henselianPoint C U W Q` at the Galois point `Spec K(C)^sep → Spec K_Q`,
with its action of `Gal(K(C)^sep/K_Q)` (weil-conjectures' `Scheme.galoisPoint` and
`GrothendieckTopology.Point.sheafFiberAction`), as an abelian group.

**`torsionCompletionSwan Λ F D`** is
`∫_{v > 0} log_{|Λ|} (|M| / |M^{G^v}|) dv`, where `M` is the local Galois module and `G^v` the
upper ramification group of `κ((t))` acting through `φ`. As `M` and `M^{G^v}` are finite
`Λ`-vector spaces, the integrand is `dim_Λ (M / M^{G^v})`; the cardinalities avoid recovering
the `Λ`-module structure on the fibre. The Galois group acts on the finite module `M` through a
finite quotient `Gal(L/K)`, so the integrand is a step function vanishing for large `v`, and
Herbrand's theorem (Serre IV §3, pp. 73–76) turns the integral into
`Σ_{i ≥ 1} (|G_i| / |G_0|) dim (M / M^{G_i})` in the lower numbering of `Gal(L/K)`, the Swan
part of Serre's formula VI §2, Cor. 1' (pp. 100–101).
Raynaud (§1, p. 130) defines the same invariant as `α^R(A) = cl_R Hom_G(P_G, M)`, with `P_G` the
projective `ℤ_ℓ[G]`-module of character `a_G − u_G` (Swan's module). For `R = Λ` a field the two
agree: the character of `P_G` is `Σ_{i ≥ 1} (G_0 : G_i)^{-1} u_{G_i}^*` (Serre VI §2, Prop. 2,
p. 100, with `G = G_0` over Raynaud's algebraically closed residue field), and pairing each
induced augmentation character with the Brauer character of `M` gives `dim (M / M^{G_i})`,
since `G_i`, `i ≥ 1`, is a `p`-group and `p ≠ ℓ`. `torsionPointSwan Λ U F z` is
`torsionCompletionSwan` for a chosen `PointCompletionChoice C z`, and `0` if there is none.

### Fixed-point multiplicity

`fixedPointStalkMap σ hx` is `𝒪_{C,x} = 𝒪_{C,σ(x)} → 𝒪_{C,x}`, Mathlib's `stalkSpecializes` for
`σ(x) = x` followed by `σ.stalkMap x`. `fixedPointMultiplicity σ x` is, if `σ(x) = x`, the
`Module.length` over `𝒪_{C,x}` of `𝒪_{C,x} / (σ^♯ a − a : a ∈ 𝒪_{C,x})`, and `0` otherwise. The
quotient is the local ring at `x` of the fixed subscheme of `σ`, the equalizer of `𝟙` and `σ`,
which is the intersection of the graph of `σ` with the diagonal. At a fixed closed point of a
smooth curve over an algebraically closed field `k`, with uniformizer `t`, the ideal is generated
by `σ^♯ t − t`: in the completion `𝒪̂_{C,x} = k[[t]]` one has `σ^♯ f(t) = f(σ^♯ t)`, and `X − Y`
divides `f(X) − f(Y)` in `k[[X, Y]]`; faithful flatness of completion brings the inclusion back
to `𝒪_{C,x}`. So the multiplicity is `v_x(σ^♯ t − t)`, which is Serre's
`i_G(σ) = v_L(σ(t) − t)` (IV §1, p. 62) for the action on the completed local ring. It is finite
when `σ ≠ 1`, because `σ^♯ t = t` would force `σ^♯ = 1` on `k[[t]]`, hence on `K(C)`, hence
`σ = 1`. At the generic point `σ^♯` is a nontrivial automorphism of the field `K(C)`, so some
`σ^♯ a − a` is a unit and the multiplicity is `0`.

## The statements

Each statement is asserted for all the data it quantifies over. The hypotheses contain no Euler
characteristic, no conductor and no ramification datum.

**`LocalTermsStatement`** (Laumon (2.2.1), p. 155: "ces entiers ne dépendent que de `F | X_(x)`
et non des choix des points géométriques"; Raynaud 1965, §2, p. 131). For every curve `X` over a
finite field `k` as in the setting and every `K ∈ Dᵇc(X)⟦E⟧`:

1. every generic geometric stalk `𝓗^i(K)_η̄` is finite-dimensional;
2. the signed sums defining `r(K)`, `s_z(K)` (at every point `z`), `r_z(K)` (at every closed
   point) and `χ_c(X_k̄, K)` have finitely many nonzero terms;
3. every `𝓗^i K` is lisse on some nonempty open `U`;
4. for every `i` and every nonempty open `U` on which `𝓗^i K` is lisse,
   `sheafSwan (𝓗^i K) z = lissePointSwan U (𝓗^i K | U) z` at every point `z`;
5. on a nonempty open `U` on which every `𝓗^i K` is lisse, `r_z(K) = r(K)` and `s_z(K) = 0`
   at every closed point `z ∈ U`;
6. `a_z(K) ≠ 0` for only finitely many closed points `z`.

Moreover, for every lisse sheaf `F` on a nonempty open `U` of `X` and every closed point `z` of
`X`, a `PointCompletionChoice X z` exists, and `lissePointSwan U F z` equals `completionSwan`
computed with any choice. The finiteness in items 1, 2 and 6 makes the `finsum`s of the
definitions, and of `AdicEulerPoincareStatement`, the intended finite sums. Items 4 and the last
clause make the chosen values independent of the choices.

**`ZeroExtensionLocalTermsStatement`** (Laumon (2.2.1), p. 155, applied to `j_!F`; the boundary
terms of (2.2.1.2), p. 156). For a curve `X`, a nonempty open `U` (dense, as `X` is integral) and
a lisse sheaf `F` on `U`: `r(j_!F) = rank F`; at a closed point `z ∈ U`, `r_z(j_!F) = rank F`,
`s_z(j_!F) = 0` and `a_z(j_!F) = 0`; at a closed point `z ∉ U`, `r_z(j_!F) = 0`,
`s_z(j_!F) = sw_z(F)` and `a_z(j_!F) = rank F + sw_z(F)`; and
`χ_c(X_k̄, j_!F) = χ_c(U_k̄, F)`.

**`CurveConstantEulerCharacteristicStatement`** (Raynaud 1965, p. 129: `χ(C, ℤ/nℤ) = χ(C) =
2 − 2g` for `n` prime to `p`, used in the proof of Lemme 1, pp. 133–134; ℓ-adically
`H^0 = H^2 = ℤ_ℓ` and `H^1 = T_ℓ J`, p. 136). Let `X` be a proper smooth geometrically connected
curve over a finite field `k` (`[IsProper X.hom]`, Mathlib's `[GeometricallyConnected X.hom]`) of
genus `g = X.hom.genus` (weil-conjectures' `AlgebraicGeometry.Scheme.Hom.genus`, the dimension of
`H^0(X, Ω¹)`). For every finite field `Λ` with `ringChar Λ ≠ ringChar k`, the groups
`H^i(X_k̄, Λ)` (`torsionCompactCohomology` of `constantTorsionSheaf Λ X`; compact support is no
restriction on a proper curve) are finite-dimensional, finitely many are nonzero, and
`χ(X_k̄, Λ) = 2 − 2g`. For every prime `ℓ ≠ p`, finitely many `H^n(X_k̄, E)` are nonzero and
`χ(X_k̄, E) = 2 − 2g`, for the monoidal unit `𝟙_` of `Dᵇc(X)⟦E⟧`. The case `Λ = 𝔽_ℓ` is the
row's `χ(C̄, 𝔽_ℓ) = 2 − 2g(C)`. Geometric connectedness makes `X_k̄` a single curve of genus `g`;
Laumon's `χ(X ⊗ k̄, ℚ̄_ℓ) = C · (2 − 2g)` for `C` geometric components is not stated here.

**`CurveAutomorphismLocalTermStatement`** (Raynaud 1965, §4, p. 136: the Weil formula (4) comes
from a Lefschetz formula and from the interpretation of the values of the Artin characters of
the inertia groups as multiplicities of the fixed points; Serre IV §1, p. 62). Let `k` be an
algebraically closed field of characteristic `p > 0` (`[Fact (ringChar k).Prime]`), `ℓ ≠ p`,
`C` a proper smooth integral curve over `k` and `σ ≠ 1` an automorphism of `C` over `k`. Then:

1. the fixed points of `σ` with nonzero multiplicity form a finite set;
2. the multiplicity at every fixed point is finite;
3. at a closed fixed point `x`, for every generator `t` of the maximal ideal of `𝒪_{C,x}`, the
   multiplicity is the length of `𝒪_{C,x} / (σ^♯ t − t)`;
4. for the graph correspondence `Correspondence.ofGraph 𝟙_ σ v` of the constant complex
   `𝟙_ = E` (legs `c₁ = 𝟙`, `c₂ = σ`), with coefficient map `v` the inverse of the unit
   isomorphism `σ^* 𝟙_ ≅ 𝟙_` of the monoidal functor `boundedConstructibleUpperStar`, and for
   every presentation `F` of its fixed locus (weil-conjectures' `Correspondence.FixedLocus`, an
   equalizer of `𝟙` and `σ` over `k`): the image of `F` in `C` is the set of fixed points with
   nonzero multiplicity, and for every open and closed subscheme `j : B → F` proper over `k`,
   the local term `(traceClass F).localTerm j` (weil-conjectures' `BorelMooreSection.localTerm`)
   is `Σ_{x ∈ B} i_x(σ)`, as an element of `End 𝟙_` of `Dᵇc(Spec k)⟦E⟧`.

By the discussion of `fixedPointMultiplicity` above, the set in item 1 is the set of closed fixed
points, and item 3 identifies the multiplicity with `i_G(σ)`. The equalizer contains no point
over the generic point, because a point of it over `x` gives a field into which `κ(x)` maps by
both `𝟙` and `σ^♯`, and `σ^♯ ≠ 1` on `K(C)`. Raynaud's remark is stated for a Galois covering
`C' → C` with group `G` and the inertia group at a point; item 4 gives the corresponding local
term for each element of `G` separately.

**`FinitePushforwardConductorStatement`** (Raynaud 1965, §1, Prop. 1(c), p. 131, and §4,
Lemmes 1–2, pp. 133–134, with the formulas (3), p. 135, and (4), p. 136; Serre VI §2, Prop. 4
and its corollary, p. 101). Let `f : Y → X` be a finite morphism of curves over a finite field
`k` (both as in the setting) that maps the generic point to the generic point, with `K(Y)`
separable over `K(X)` of degree `n`. Write `δ_y = curveDifferentExponent f y` (the Library's
local different exponent, from `CurveRiemannHurwitz`) and `e_y = f.ramificationIndex y`
(weil-conjectures' `AlgebraicGeometry.Scheme.Hom.ramificationIndex`). Here `f_* = f_!` is
`boundedConstructibleLowerShriek ℓ f`. For every `K ∈ Dᵇc(Y)⟦E⟧` and every closed point `x` of
`X`, with sums over the closed points `y` of `Y` above `x`:

1. `r(f_*K) = n r(K)`;
2. `deg x · r_x(f_*K) = Σ_y deg y · r_y(K)`;
3. `deg x · s_x(f_*K) = Σ_y deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))`;
4. `deg x · a_x(f_*K) = Σ_y deg y · (a_y(K) + δ_y r(K))`;
5. `χ_c(X_k̄, f_*K) = χ_c(Y_k̄, K)`.

If moreover `X` is proper, only finitely many `δ_y` are nonzero and
`χ_c(Y_k̄, E) = n χ_c(X_k̄, E) − Σ_y deg y · δ_y` (Riemann–Hurwitz).

With `f_y = [κ(y) : κ(x)]`, so that `deg y = f_y deg x`, items 2–4 say
`r_x(f_*K) = Σ_y f_y r_y(K)`, `s_x(f_*K) = Σ_y f_y (s_y(K) + (δ_y + 1 − e_y) r(K))` and
`a_x(f_*K) = Σ_y f_y (a_y(K) + δ_y r(K))`. The derivation: `f_*` is exact, so it commutes with
cohomology sheaves. The geometric points of `Y` over `x̄` are `f_y` in number above each `y`, and
over `η̄_X` there are `n`, which gives items 1 and 2. The local monodromy of `f_*G` at `x` is, by
Mackey's formula, `⊕_y Ind_{D_y}^{D_x}` of the local monodromy of `G` at `y`. Swan conductors
only depend on the semisimplification restricted to inertia, on which inertia acts through a
finite quotient (Grothendieck's monodromy theorem), so finite groups suffice. Serre's corollary
to VI §2, Prop. 4 gives the Artin conductor `a(Ind w) = v_x(𝔡_y) dim w + f_y a(w)`, with
discriminant exponent `v_x(𝔡_y) = f_y δ_y`. The inertia invariants of `Ind w` have dimension
`f_y dim w^{I_y}`, and `dim Ind w = e_y f_y dim w`. Subtracting the tame parts gives
`sw(Ind w) = f_y (sw(w) + (δ_y + 1 − e_y) dim w)`, which is item 3 and, over Raynaud's
algebraically closed residue field (`f_y = 1`, `d = δ`), his Prop. 1(c)
`α(A) = α(A') + d_1(K'/K) cl(A')`, `d_1 = d + 1 − [K' : K]`. Item 4 follows from items 1–3 and
the fundamental identity `Σ_y e_y f_y = n`. Item 5 holds because `f` is finite. The
Riemann–Hurwitz clause is the formula over `k̄`, summed over the components of `Y_k̄` and
`X_k̄`: each closed point `y` splits into `deg y` geometric points, each with different exponent
`δ_y`, because `k̄ / k` is unramified. For geometrically connected `X` and `Y` it is
`CurveRiemannHurwitzDifferentStatement` (in `CurveRiemannHurwitz`) combined with
`CurveConstantEulerCharacteristicStatement`.

**The sign of the discriminant term.** In the proof of Lemme 1 (p. 134) Raynaud prints the
Hurwitz formula as `χ(C') = [K' : K] χ(C) + d(K' : K)`, where `χ(C) = 2 − 2g` (p. 129) and
`d(K' : K)` is the degree of the discriminant of `K'` over `K` (p. 131, Prop. 1(c)). With these
conventions the discriminant term is subtracted, as in the Riemann–Hurwitz clause above. The
canonical divisor equation `K_{C'} = f^*K_C + D_f`, with `D_f` the different divisor, gives
`2g(C') − 2 = [K' : K](2g(C) − 2) + deg D_f`, that is `χ(C') = [K' : K] χ(C) − deg D_f`. Over
Raynaud's algebraically closed base every residue degree is `1`, so `deg D_f = Σ_y δ_y`, which
is `d(K' : K)` because the discriminant is the norm of the different (Serre III §3, Prop. 6,
p. 50). Over the finite field `k` a closed point `y` of `Y` splits into `deg y` geometric points,
each with exponent `δ_y`, which gives the term `Σ_y deg y · δ_y` of the Lean. Lemme 1 itself
needs the minus sign: by Prop. 1(c) and the decomposition of the local cohomology of `f_*A'`,
`ε_x(f_*A') = Σ_{x' ↦ x} (ε_{x'}(A') + d_{x'} cl(A'_η̄))`, with `d_{x'}` the local discriminant
degree, so formula (2) for `f_*A'` reduces to formula (2) for `A'` exactly when
`χ(C') = [K' : K] χ(C) − d(K' : K)`. For example, the map `u ↦ u²` of the projective line over
an algebraically closed field of characteristic `3` has degree `2` and is ramified only at
`u = 0` and `u = ∞`, with `e = 2` prime to `3`, so `δ = 1` at both points; indeed
`χ(ℙ¹) = 2 = 2 · 2 − 2`, while the printed sign would give `6`. `CurveRiemannHurwitz.md` makes
the same correction.

**`TorsionEulerPoincareStatement`** (Raynaud 1965, §3, Théorème 1, formula (2), and its forms
(2 bis) and (2 ter), p. 133, proved in §4, pp. 133–137). Let `X` be a proper smooth integral curve
over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field with
`ringChar Λ ≠ ringChar k`, and `F` a finite locally constant étale sheaf of `Λ`-modules on `U`
(weil-conjectures' `Scheme.IsFiniteLocallyConstantSheaf`: locally constant with finitely
generated stalks). Then:

1. every `H^i_c(U_k̄, F)` is finite-dimensional, and finitely many are nonzero;
2. at every closed point `z ∉ U`, a `PointCompletionChoice X z` exists and `torsionPointSwan`
   equals `torsionCompletionSwan` computed with any choice;
3. `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) − Σ_{z ∉ U} deg z · sw_z(F)`, the sum over the closed
   points outside `U`.

**`AdicEulerPoincareStatement`** (Laumon, Théorème (2.2.1.2), p. 156; Raynaud 1965, §3,
Théorème 1, p. 133). Let `X` be a proper smooth integral curve over a finite field `k` and `ℓ` a
prime different from its characteristic.

1. For a lisse sheaf `F` on a nonempty open `U ⊆ X`,
   `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, E) − Σ_{z ∉ U} deg z · sw_z(F)`, the sum over the closed
   points outside `U`.
2. For every `K ∈ Dᵇc(X)⟦E⟧`, `χ(X_k̄, K) = r(K) · χ(X_k̄, E) − Σ_z deg z · a_z(K)`, the sum over
   all closed points.

Part 2 is Laumon's formula; the sum is finite by item 6 of `LocalTermsStatement`. Part 1 follows
from part 2 applied to `j_!F` and to the extension by zero of the constant sheaf `E_U`, with the
local terms of `ZeroExtensionLocalTermsStatement`.

## Comparison with the sources

- **Base field.** Raynaud works over an algebraically closed field `k` of characteristic `p`
  with a complete connected smooth curve `C` (p. 129). The statements here are over a finite
  field, with Euler characteristics of the geometric fibre `X_k̄`, as in Laumon (2.2.1.2). A
  closed point `z` of degree `d` splits into `d` points of `X_k̄`, all with the same ranks and
  Swan conductor (the Swan conductor is unchanged by unramified extension of the local field,
  which leaves the inertia group and its upper ramification groups unchanged). So Raynaud's sum
  over `C(k)` becomes `Σ_z deg z · (…)`. If `X` is not geometrically connected, `X_k̄` is a
  disjoint union of curves and the formulas are the sums of Raynaud's over its components; this is
  why the rank term is multiplied by `χ_c(U_k̄, Λ)` rather than by `2 − 2g − s`.
- **Local terms.** Raynaud's `ε_x(A) = α_x(A) + cl(A_η̄) − Σ_i (−1)^i cl H^i_x(A)` (p. 131,
  formula (1)) uses local cohomology. The localization triangle on the strict henselization gives
  `Σ_i (−1)^i dim H^i_x(A) = dim A_x̄ − χ(I_x, A_η̄)`, and `χ(I_x, M) = 0` for a finite module of
  order prime to `p`: the wild inertia `P_x` is pro-`p`, and the tame quotient is procyclic, so
  its `H^0` and `H^1` of `M^{P_x}` have the same size. Hence `ε_x(A) = sw_x(A) + r(A) − r_x(A)`,
  which is Laumon's `a_x`. Raynaud's `α_x` is the Swan conductor (see `torsionCompletionSwan`).
- **Open curves.** Raynaud's (2 bis) and (2 ter) (p. 133) use the ordinary cohomology
  `χ_R(U, A|U)` and `χ(U) = 2 − 2g − s`. `TorsionEulerPoincareStatement` uses compact supports:
  it is Raynaud's (2) applied on `X` to `j_!F`. For `z ∈ U` the local term of `j_!F` vanishes,
  and for `z ∉ U` it is `rank F + sw_z(F)` by the previous item, since `(j_!F)_z̄ = 0`. With
  `χ(C) = 2 − 2g` this gives `χ_c(U, F) = (2 − 2g − s) rank F − Σ_{z ∉ U} sw_z(F)`, and
  `2 − 2g − s = χ_c(U, Λ)` is the case `F = Λ`.
- **The Hurwitz formula in Lemme 1.** Raynaud prints `χ(C') = [K' : K] χ(C) + d(K' : K)`
  (p. 134). With his `χ(C) = 2 − 2g` (p. 129) and `d` the degree of the discriminant (p. 131),
  the discriminant term has a minus sign, and the Riemann–Hurwitz clause of
  `FinitePushforwardConductorStatement` subtracts it; the paragraph after that statement gives
  the derivation and a check.
- **Coefficients.** Raynaud's `R`-sheaves have coefficients in a ring `R` and Euler
  characteristics in the Grothendieck group, `cl_R`. Here `R = Λ` is a finite field and `cl_R`
  is the dimension. Laumon's coefficient field `ℚ̄_ℓ` ((0.1), p. 134) is `E = PadicAlgCl ℓ`,
  Mathlib's fixed algebraic closure of `ℚ_ℓ`; the complexes have coefficients in the
  corresponding condensed ring `Profinite.padicAlgClRingObj ℓ` (see the setting), in place of
  Deligne's category `D^b_c(X, ℚ̄_ℓ)` of Laumon (0.5).
- **Projective and proper.** Laumon (2.2.1.2) assumes `X` projective and writes
  `χ(X ⊗ k̄, K)`; here `X` is proper and `χ` is `χ_c`, which is the same for proper `X`.
  Laumon's value `χ(X ⊗ k̄, ℚ̄_ℓ) = C (2 − 2g)` is not part of `AdicEulerPoincareStatement`,
  which keeps `χ(X_k̄, E)` as a term; `CurveConstantEulerCharacteristicStatement` computes it as
  `2 − 2g` when `X` is geometrically connected.
- **Real values.** Laumon's `s_x`, `a_x` are integers. Here Swan terms and conductors are real
  numbers (`ladicSwan` and the integral are real-valued). The statements do not assert
  integrality.
- **Swan conductors through completion data.** Laumon's `s_x(F) = s(F_η̄x)` is the Swan
  conductor of the representation of the Galois group of the henselian trait at `x`. Here the
  decomposition field `K_Q` stands for the fraction field of the henselization, and its upper
  ramification filtration is transported from `κ((t))` along a completion datum. The independence
  of the datum, of the place `Q` above `z` and of the neighbourhood is asserted in
  `LocalTermsStatement` and, with finite coefficients, in `TorsionEulerPoincareStatement`.

## External declarations and axioms

The environment is that of the Library: Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, weil-conjectures
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The inventory below is complete for
weil-conjectures and the Library: it lists every constant of these two libraries that occurs in
the elaborated type or value of a declaration of this module, including the instances,
structure projections and auxiliary proof terms that elaboration inserts. It was computed from
the compiled module (the constants occurring in each of its declarations, grouped by defining
module), and `#print axioms` (`Lean.collectAxioms`) was run on each listed constant.

**Axiom status.** Each of the 119 weil-conjectures constants and each Library constant below
reports exactly `[propext, Classical.choice, Quot.sound]`; none depends on `sorryAx`. The
seven statements of the module report the same three axioms. The Mathlib and Lean core
constants that occur report subsets of these three axioms.

### weil-conjectures declarations named in the module

Each row reports `[propext, Classical.choice, Quot.sound]`.

| Declaration | Module (`WeilConjectures.…`) | Use |
|---|---|---|
| `AlgebraicGeometry.ProEtale.AdicSheaf`, `AlgebraicGeometry.ProEtale.AdicSheaf.forget` | `SixFunctors.ProEtale.Adic.Module` | ℓ-adic sheaves; the forgetful functor in `genericStalk` |
| `AlgebraicGeometry.ProEtale.adicUpperStar` (notation `(f)^*ᵃ[ℓ]`) | `SixFunctors.ProEtale.Adic.Module` | restriction to an open in `sheafSwan` and `LocalTermsStatement` |
| `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf`, `AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.isAdicConstructibleSheaf` | `SixFunctors.ProEtale.Adic.Constructible` | lissity; a lisse sheaf is constructible (in `lisseComplex`) |
| `AlgebraicGeometry.ProEtale.IsAdicConstructibleSheaf.isConstructibleModuleObject` | `SixFunctors.ProEtale.Adic.CondensedModelConstructible` | the condensed model of a constructible sheaf is constructible (in `lisseComplex`) |
| `AlgebraicGeometry.ProEtale.LisseSheaf` | `SixFunctors.ProEtale.Adic.LisseMonodromy` | lisse sheaves |
| `AlgebraicGeometry.ProEtale.stalkFunctor` | `SixFunctors.ProEtale.Adic.StalkEvaluation` | the generic geometric stalk |
| `AlgebraicGeometry.ProEtale.adicSheafEquivCondensedMod` | `SixFunctors.ProEtale.Adic.CondensedModelEquivalence` | ℓ-adic sheaves as condensed modules |
| `AlgebraicGeometry.WeilCoefficients.toModuleCat` | `SixFunctors.ProEtale.Adic.ConstantSheaf` | a stalk as an `E`-vector space |
| `AlgebraicGeometry.ProEtale.BoundedConstructible` (notation `Dᵇc(X)⟦Λ⟧`) | `ConstructibleSheaf.ProEtaleModule.DerivedCategory` | bounded constructible complexes |
| `Profinite.padicAlgClRingObj` | `CategoryTheory.RingObjects.Condensed.EllAdic` | the condensed coefficient ring of `E` |
| `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerShriek` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStar` | `f_! = f_*` for finite `f` |
| `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleOpenImmersionLowerShriek`, `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleUpperStar` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible` | `j_!`; `σ^*` in the graph correspondence |
| `AlgebraicGeometry.ProEtale.CondensedRing.monoidal_boundedConstructibleUpperStar` (instance) | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible` | the unit isomorphism `σ^* 𝟙 ≅ 𝟙` (`Functor.Monoidal.εIso`) |
| `AlgebraicGeometry.ProEtale.CondensedRing.monoidalCategory_boundedConstructible` (instance) | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleBraided` | the unit `𝟙_`, the constant complex `E` |
| `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructible_singleFunctor_zero_obj` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum` | a constructible sheaf in degree `0` is in `Dᵇc` |
| `AlgebraicGeometry.WeilComplex.homologySheaf` | `WeilSheaf.Category` | cohomology sheaves of the Weil realization |
| `AlgebraicGeometry.WeilComplex.compactlySupportedCohomology` | `WeilSheaf.Cohomology` | `H^n_c(X_k̄, K)` |
| `AlgebraicGeometry.WeilSheaf.stalk` | `WeilSheaf.Stalk` | geometric stalks at closed points |
| `FrobeniusModule.carrier` | `ZetaLinearAlgebra.FrobeniusModule` | the underlying `E`-vector space |
| `AlgebraicGeometry.Etale.compactlySupportedCohomology` | `SixFunctors.Etale.Derived.LowerShriek` | torsion `H^i_c` |
| `AlgebraicGeometry.Etale.upperStar` | `SixFunctors.Etale.UpperLowerStar.Defs` | étale pullback |
| `AlgebraicGeometry.Scheme.Hom.geometricFiberToAlgebraicClosure`, `AlgebraicGeometry.Scheme.Hom.geometricFiberProj` | `AlgebraicGeometry.GeometricFrobenius` | the geometric fibre `Y_k̄` |
| `AlgebraicGeometry.HasCompactification` | `Compactification.Defs` | compactifiable morphisms |
| `AlgebraicGeometry.HasCompactification.pullback_snd` | `Compactification.BaseChange` | the local instance for `Y_k̄ → Spec k̄` |
| `AlgebraicGeometry.Scheme.galoisPoint`, `AlgebraicGeometry.Scheme.galoisPointAct` | `AlgebraicGeometry.Sites.GaloisModule` | the geometric point of `Spec K_Q` and its Galois action |
| `CategoryTheory.GrothendieckTopology.Point.sheafFiberAction` | `CategoryTheory.Sites.Point.GroupAction` | the local Galois module of a torsion sheaf |
| `AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf` | `ConstructibleSheaf.Defs` | finite locally constant sheaves |
| `AlgebraicGeometry.Scheme.finitePoints` | `ZetaFunction` | closed points |
| `AlgebraicGeometry.Scheme.Hom.degreeOver` | `ZetaSeries` | `deg z` |
| `AlgebraicGeometry.Scheme.Hom.genus` | `AlgebraicGeometry.Curve` | the genus |
| `AlgebraicGeometry.Scheme.Hom.ramificationIndex`, `AlgebraicGeometry.Scheme.Hom.functionFieldMap` | `AlgebraicGeometry.Curve.DivisorPullback` | `e_y`; the extension `K(X) → K(Y)` |
| `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.ofGraph`, `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus`, `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus.F`, `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus.ι` | `TraceFormula.Correspondence` | the graph correspondence and its fixed locus |
| `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.traceClass` | `TraceFormula.TraceClass` | the trace class |
| `AlgebraicGeometry.ProEtale.CondensedRing.BorelMooreSection.localTerm` | `TraceFormula.Dualizing` | the local term |
| `AlgebraicGeometry.ProEtale.CondensedRing.point` | `TraceFormula.Basic` | the point `Spec k` |

### weil-conjectures declarations inserted by elaboration

These are instances, structure projections, types and auxiliary proof terms that occur in the
elaborated declarations without being named in the source, grouped by defining module. Each
reports `[propext, Classical.choice, Quot.sound]`.

- `WeilConjectures.AlgebraicGeometry.AffineSpaceEmbedding`:
  `AlgebraicGeometry.quasiCompact_overRestrict_hom`.
- `WeilConjectures.AlgebraicGeometry.EtaleChartComparison.EtaleChartComparisonIsos`:
  `AlgebraicGeometry.ProEtale.EtaleChartComparison.etWeakSheafify`.
- `WeilConjectures.AlgebraicGeometry.FiniteTypeDirectImageSingleConstructible`:
  `AlgebraicGeometry.ProEtale.CondensedRing.source_noetherian` (private),
  `AlgebraicGeometry.ProEtale.CondensedRing.target_noetherian` (private).
- `WeilConjectures.AlgebraicGeometry.GenericFiber.SpreadingOut`:
  `AlgebraicGeometry.instNoetherianSpaceCarrierCarrierCommRingCatToScheme_weilConjectures`.
- `WeilConjectures.AlgebraicGeometry.GeometricFrobenius`:
  `AlgebraicGeometry.Scheme.Hom.geometricFiber`.
- `WeilConjectures.AlgebraicGeometry.InternalSectionTotalComparison`:
  `AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid`.
- `WeilConjectures.AlgebraicGeometry.SectionRepresentativeTensorArrow`:
  `AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal`.
- `WeilConjectures.AlgebraicGeometry.SpecAlgebraicClosure`:
  `AlgebraicGeometry.Scheme.specAlgebraicClosure`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory`:
  `HasDerivedCategory.ofIsGrothendieckAbelian`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify`:
  `CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.hasSheafify_smallEtaleTopology`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs`:
  `AlgebraicGeometry.ProEtale.sheafBraidedCategory`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalCategory`,
  `AlgebraicGeometry.ProEtale.sheafSymmetricCategory`,
  `CategoryTheory.GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`,
  `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_2`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution`:
  `AlgebraicGeometry.ProEtale.hasFunctorialFlatResolution_sheaf`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits`:
  `AlgebraicGeometry.ProEtale.preservesFiniteColimits_tensorLeft_sheaf`,
  `AlgebraicGeometry.ProEtale.sheafMonoidalClosed`.
- `WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf`:
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_proEtTopology`,
  `CategoryTheory.GrothendieckTopology.isGrothendieckAbelian_sheaf_smallEtaleTopology`.
- `WeilConjectures.CategoryTheory.InternalSectionTensorComparison`:
  `CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`.
- `WeilConjectures.CategoryTheory.ModuleObjects.DerivedCategory`:
  `CategoryTheory.Mod.derivedMonoidalCategory`.
- `WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian`:
  `CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures`.
- `WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian`: `CategoryTheory.Mod.instAbelian`.
- `WeilConjectures.CategoryTheory.RingObjects.Ab`: `AddCommGrpCat.monoidalCategory`,
  `AddCommGrpCat.monoidalClosed`, `AddCommGrpCat.monoidalPreadditive`,
  `AddCommGrpCat.symmetricCategory`.
- `WeilConjectures.CategoryTheory.RingObjects.Condensed.EllAdic`:
  `Profinite.isCommMonObj_padicAlgClRingObj`, `Profinite.padicAlgClCondensedRing`,
  `Profinite.padicIntegersRingObj._proof_1`, `Profinite.padicIntegersRingObj._proof_2`.
- `WeilConjectures.CategoryTheory.RingObjects.RingPresheaf`:
  `CategoryTheory.Sheaf.monObj_sheafCompose_obj`.
- `WeilConjectures.Compactification.Defs`: `AlgebraicGeometry.HasCompactification.isSeparated`,
  `AlgebraicGeometry.HasCompactification.locallyOfFiniteType`,
  `AlgebraicGeometry.HasCompactification.of_isProper`.
- `WeilConjectures.Compactification.NagataCompactification`:
  `AlgebraicGeometry.instHasCompactification`.
- `WeilConjectures.ConstructibleSheaf.ProEtaleModule.DerivedCategory`:
  `AlgebraicGeometry.ProEtale.boundedConstructible`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_1`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_2`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_3`,
  `AlgebraicGeometry.ProEtale.boundedConstructible._proof_5`.
- `WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic`:
  `CategoryTheory.Abelian.HasFunctorialFlatResolution`.
- `WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB`:
  `ModuleCat.isGrothendieckAbelian_of_commRing`.
- `WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal`:
  `CategoryTheory.Sheaf.monoidalPreadditive`.
- `WeilConjectures.SixFunctors.ProEtale.Adic.ConstantSheaf`:
  `AlgebraicGeometry.ProEtale.adicConstantSheaf`, `AlgebraicGeometry.WeilCoefficients`.
- `WeilConjectures.SixFunctors.ProEtale.Adic.FiniteEtaleLisse`:
  `AlgebraicGeometry.ProEtale.adicLisseSheaf`.
- `WeilConjectures.SixFunctors.ProEtale.Adic.Module`:
  `AlgebraicGeometry.ProEtale.AdicSheaf._proof_1`.
- `WeilConjectures.SixFunctors.ProEtale.Adic.Ring`:
  `AlgebraicGeometry.ProEtale.adicConstantSheaf.monObj`.
- `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Basic`:
  `AddCommGrpCat.hasFunctorialFlatResolution`, `AlgebraicGeometry.ProEtale.condensedRingObj`,
  `AlgebraicGeometry.ProEtale.isCommMonObj_condensedRingObj`,
  `AlgebraicGeometry.ProEtale.laxBraided_upperStarFromPoint`,
  `AlgebraicGeometry.ProEtale.pointLowerStar._proof_1`,
  `AlgebraicGeometry.ProEtale.upperStarFromPoint`.
- `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`:
  `AlgebraicGeometry.ProEtale.CondensedRing.isMonoidal_boundedConstructible`.
- `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulatedBasic`:
  `AlgebraicGeometry.noetherianSpace_left_of_locallyOfFiniteType`.
- `WeilConjectures.TraceFormula.Basic`:
  `AlgebraicGeometry.ProEtale.CondensedRing.instLocallyOfFiniteTypeHomSchemePoint`,
  `AlgebraicGeometry.ProEtale.CondensedRing.instQuasiCompactHomSchemePoint`.
- `WeilConjectures.TraceFormula.Correspondence`:
  `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.C`,
  `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus.isSeparated`,
  `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus.locallyOfFiniteType`,
  `AlgebraicGeometry.ProEtale.CondensedRing.Correspondence.FixedLocus.quasiCompact`.
- `WeilConjectures.TraceFormula.Specialization.PointsSupport`:
  `AlgebraicGeometry.ProEtale.CondensedRing.instLocallyOfFiniteTypeHomSchemeOpensOver`.
- `WeilConjectures.WeilSheaf.Category`: `AlgebraicGeometry.WeilComplex`,
  `AlgebraicGeometry.WeilSheaf`, `AlgebraicGeometry.instCategoryWeilComplex`,
  `AlgebraicGeometry.instCategoryWeilSheaf`.
- `WeilConjectures.ZetaLinearAlgebra.FrobeniusModule`: `FrobeniusModule.addCommGroup`,
  `FrobeniusModule.module`.

The module also removes two weil-conjectures instances locally (`attribute [-instance]`), so
that instance search selects the monoidal and derived-category structures above:
`CategoryTheory.sfbRegularAbMonoidal`
(`WeilConjectures.CategoryTheory.ProEtaleCoefficients.RegularScalarExtensionMultiplication`)
and `WeilConjectures.CompletedCoefficientPushforward.hasDerived`
(`WeilConjectures.SmoothPurity.CompletedCoefficientPushforward.CompletedCoefficientPushforwardModels`).
They occur in no declaration of the module; both report `[propext, Classical.choice, Quot.sound]`.

### Library declarations

Each row reports `[propext, Classical.choice, Quot.sound]`.

| Declaration | Module |
|---|---|
| `Langlands.Henniart.Laumon.boundaryMonodromy`, `Langlands.Henniart.Laumon.henselianPoint`, `Langlands.Henniart.Laumon.placeDecompositionField`, `Langlands.Henniart.Laumon.curveGenericPoint` | `Langlands.Correspondence.Laumon.BoundaryMonodromy` |
| `Langlands.Henniart.Laumon.ladicSwan` | `Langlands.Correspondence.Laumon.Slopes` |
| `Langlands.Henniart.Laumon.weilRealization` | `Langlands.Correspondence.Laumon.FourierRealization` |
| `Langlands.Henniart.Laumon.curveDifferentExponent` | `Langlands.Correspondence.Laumon.CurveRiemannHurwitz` |
| `Langlands.Henniart.Laumon.fact_ringChar_prime` (instance) | `Langlands.Correspondence.Laumon.Traits` |
| `Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup` | `Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute` |
| `Langlands.LocalGalois.SepClosed.closureValuation` | `Langlands.Galois.Local.AbsoluteDefinitions` |
| `Langlands.LocalField.Laurent.valuativeRel` (local instance), `Langlands.LocalField.Laurent.localField` (instance) | `Langlands.LocalField.LaurentSeries` |

The docstring of `PlaceCompletionDatum` also cites
`Langlands.Henniart.Laumon.PlaceCompletionStatement`
(`Langlands.Correspondence.Laumon.PlaceCompletion`), whose clauses the structure records; the
module does not import it, and no declaration of the module uses it.

### Principal Mathlib declarations

| Declaration | Module | `#print axioms` |
|---|---|---|
| `PadicAlgCl` | `Mathlib.NumberTheory.Padics.Complex` | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicClosure`, `SeparableClosure` | `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure`, `Mathlib.FieldTheory.IsSepClosed` | `propext`, `Classical.choice`, `Quot.sound` |
| `LaurentSeries` | `Mathlib.RingTheory.LaurentSeries` | `propext` |
| `DerivedCategory.homologyFunctor`, `DerivedCategory.singleFunctor` | `Mathlib.Algebra.Homology.DerivedCategory.HomologySequence`, `Mathlib.Algebra.Homology.DerivedCategory.Basic` | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicGeometry.Scheme.functionField`, `AlgebraicGeometry.IsAffineOpen.primeIdealOf` | `Mathlib.AlgebraicGeometry.FunctionField`, `Mathlib.AlgebraicGeometry.AffineScheme` | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicGeometry.GeometricallyConnected` | `Mathlib.AlgebraicGeometry.Geometrically.Connected` | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicGeometry.Scheme.smallEtaleTopology`, `AlgebraicGeometry.Scheme.pointSmallEtale` | `Mathlib.AlgebraicGeometry.Sites.Etale`, `Mathlib.AlgebraicGeometry.Sites.EtalePoint` | `propext`, `Classical.choice`, `Quot.sound` |
| `CategoryTheory.GrothendieckTopology.Point.sheafFiber`, `CategoryTheory.constantSheaf` | `Mathlib.CategoryTheory.Sites.Point.Basic`, `Mathlib.CategoryTheory.Sites.ConstantSheaf` | `propext`, `Classical.choice`, `Quot.sound` |
| `CategoryTheory.Functor.Monoidal.εIso` | `Mathlib.CategoryTheory.Monoidal.Functor` | `propext` |
| `AlgebraicGeometry.Scheme.Hom.stalkMap`, `TopCat.Presheaf.stalkSpecializes` | `Mathlib.AlgebraicGeometry.Scheme`, `Mathlib.Topology.Sheaves.Stalks` | `propext`, `Classical.choice`, `Quot.sound` |
| `Module.finrank`, `Module.length` | `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.RingTheory.Length` | `propext`, `Classical.choice`, `Quot.sound` |
| `finsum`, `Int.negOnePow` | `Mathlib.Algebra.BigOperators.Finprod`, `Mathlib.Algebra.Ring.NegOnePow` | `propext`, `Classical.choice`, `Quot.sound`; `propext`, `Quot.sound` |
| `MeasureTheory.integral`, `Real.logb` | `Mathlib.MeasureTheory.Integral.Bochner.Basic`, `Mathlib.Analysis.SpecialFunctions.Log.Base` | `propext`, `Classical.choice`, `Quot.sound` |

The module defines no second version of the cohomology, stalk, monodromy, slope or different
notions: it uses the declarations above.

## Sources

- Gérard Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
  conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, `laumon-1987-fourier-weil`, file
  `/home/taskhub/central-library/Laumon--Transformation de Fourier, constantes d'equations fonctionnelles et conjecture de Weil--1987.pdf`,
  SHA-256 `c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`; printed page =
  PDF page + 129. Used: (0.1), the coefficient field `ℚ̄_ℓ`, a fixed algebraic closure of
  `ℚ_ℓ`, and (0.5), the category `D^b_c(X, ℚ̄_ℓ)`, p. 134; (2.2.1), the local terms `r`, `r_x`,
  `s_x`, `a_x` and their extension to complexes, p. 155; Theorem (2.2.1.2), p. 156.
- Michel Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), `raynaud-1965-bourbaki-286-euler-poincare`, file
  `/home/taskhub/pilot/literature/Raynaud - Caracteristique d'Euler-Poincare d'un faisceau et cohomologie des varietes abeliennes (Seminaire Bourbaki 286).pdf`,
  SHA-256 `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`; printed page = PDF
  page + 127. Used: the setting and `χ(C, ℤ/nℤ) = 2 − 2g`, p. 129; §1, `α^R(A)` via Swan's
  module, p. 130; Prop. 1 and §2, formula (1) for `ε_x`, p. 131; §3, Théorème 1, (2), (2 bis),
  (2 ter) and `χ(U) = 2 − 2g − s`, p. 133; §4, Lemme 1, pp. 133–134, Lemme 2, p. 134,
  formula (3), p. 135, and formula (4) with the remark on Lefschetz and fixed-point
  multiplicities, p. 136. The formulas were read on images of the pages, since text extraction
  drops them.
- Jean-Pierre Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979,
  `serre-1979-local-fields`, file `/home/taskhub/central-library/Serre--Local Fields--1979.pdf`,
  SHA-256 `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`; printed page = PDF
  page − 7. Used: III §3, Prop. 6 (the discriminant is the norm of the different), p. 50; IV §1,
  `i_G(s) = v_L(s(x) − x)`, p. 62; IV §3, upper numbering and Herbrand's theorem, pp. 73–76;
  VI §2, Prop. 2 and Cor. 1' (`f(χ) = Σ_i (g_i / g_0) codim V^{G_i}`), pp. 100–101, and Prop. 4
  with its corollary (`f(ψ*) = v_K(𝔡_{K'/K}) ψ(1) + f_{K'/K} f(ψ)`), p. 101.

## Scope

The module states the seven propositions and proves none of them. Laumon's Lemma (2.2.1.1),
lissity of perverse sheaves, and the rank formulas for the Fourier transform of Laumon (2.3.1)
are outside it. Compilation and `#print axioms` confirm that the module elaborates, that the
seven statements are propositions, and that only the standard axioms are used. They do not
establish the mathematics asserted.
