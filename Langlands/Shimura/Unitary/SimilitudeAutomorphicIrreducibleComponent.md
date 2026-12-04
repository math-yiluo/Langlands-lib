# An irreducible admissible `(𝔤, K_∞)`-module in a realized `L²` summand of `GG`

Let `D : CentralSimpleUnitaryData E K A n` be central simple algebra data
with Harris signature charts `C`, with `hD : D.IsDivision` and Harris's rank
alternative `hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished`, let
`GG = D.rationalGroupScheme` be the similitude group scheme over `ℚ`, assumed
connected reductive (`hG`), and let `𝒜(GG) = D.automorphicForms C` be the
automorphic forms on `GG(ℝ) × GG(𝔸_f)`
(`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`), with the actions of
Kottwitz's group `K_∞ = D.archimedeanCentralizer C` (`automorphicKAction`),
of `𝔤_ℂ = D.complexLieAlgebra` (`automorphicLie`) and of `GG(𝔸_f)`
(`automorphicFiniteAction`). Let `K_c = D.archimedeanCompact C` be the compact
part of `K_∞` (the elements of multiplier one,
`Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact`).

The setting of the main results is that of `exists_automorphicFormsRealization`
(`Langlands.Shimura.Unitary.SimilitudeAutomorphicRealization`): `K₀` is a
maximal compact subgroup of `GG(𝔸)` whose archimedean part is
`D.infiniteArchimedeanCompact C` (the compact part `K_c` on the infinite
adelic points), `rho : GG → GL_N` a matrix representation that is a closed
immersion of group schemes (`IsClosedSubgroup rho`, from
`Langlands.GroupScheme.Reductive.Basic`; closed image alone does not suffice,
for instance the trivial representation `GG → GL_1` has closed image `{1}`
but is not a closed immersion), `hsmooth` a smoothness datum of `GG`, and `V`
an irreducible closed subrepresentation of `L²(A_G GG(ℚ) \ GG(𝔸))` for the
canonical measure. The finite vectors of `V` are
`V ⊓ canonicalL2FiniteSubmodule hG K₀`.

The module proves that the realization of these finite vectors as automorphic
forms contains a subspace that is irreducible and admissible for `K_∞` and
`𝔤_ℂ`. This is the familiar statement that the `(𝔤, K_∞)`-module of an
irreducible automorphic representation has an irreducible admissible
archimedean factor (compare Borel–Jacquet, *Automorphic forms and
automorphic representations*, Corvallis 1979, §4, and Harish-Chandra's
finiteness theorem for the admissibility). Its
proof here is derived from the Library's results on `L²` summands of
reductive group schemes, as described below.

## Statements

In the namespace `Langlands.Shimura.CentralSimpleUnitaryData`:

* `exists_automorphicFormsRealization_lieDerivative`: in the setting above,
  there is an injective linear map
  `Ψ : V ⊓ canonicalL2FiniteSubmodule hG K₀ → 𝒜(GG)` with all the properties
  stated by `exists_automorphicFormsRealization` (automorphy and left
  `A_G GG(ℚ)`-invariance of the pulled-back forms, almost-everywhere
  representation of `w` by `Ψ w`, the compact part `K_c` and `GG(𝔸_f)`
  acting compatibly with the `L²` right translations, the image stable under
  `K_∞` and `𝔤_ℂ`) and in addition: for every tangent vector `X` of the
  infinite adelic points `GG(𝔸_{ℚ,∞})` at `1` (an element of the model space
  `InfiniteAdelicGroupPoints.smoothModel ℚ d`), every `x ∈ 𝔤_ℂ` with
  `D.complexAdelicLieEquiv C hsmooth x = 1 ⊗ X`, and every finite vector `w`,
  the `L²` Lie derivative `lieDerivative … X w` of `w` along `X` (for the
  right regular representation restricted to `GG(𝔸_{ℚ,∞})`) is a finite vector
  `y` with `Ψ y = R(x) Ψ w`.
* `automorphicFiniteAction_apply_coe`: `(h · φ)(x, g) = φ(x, g h)`.
* `exists_isOpen_automorphicFiniteAction_eq φ`: every automorphic form is
  fixed by an open subgroup of `GG(𝔸_f)`.
* `compactKAction : Representation ℂ K_c 𝒜(GG)` is the restriction of the
  `K_∞`-action to `K_c` (`compactKAction_apply`).
* `continuous_automorphicKAction φ ℓ`: for every automorphic form `φ` and
  every linear form `ℓ` on `𝒜(GG)`, `k ↦ ℓ(k · φ)` is continuous on `K_∞`.
* `isLocallyFinite_compactKAction` and `isWeaklyContinuous_compactKAction`:
  the `K_c`-action is locally finite and weakly continuous in the sense of
  `Langlands.Automorphic.PlaceComponentDetection`.
* `levelFixed M U` is the subspace of `φ ∈ M` fixed by every `u ∈ U`, for a
  subspace `M ≤ 𝒜(GG)` and a subgroup `U ≤ GG(𝔸_f)`; `levelFixed_le`,
  `automorphicFiniteAction_compactKAction`,
  `automorphicFiniteAction_automorphicLie_apply` (the `GG(𝔸_f)`-action
  commutes with the `K_c`- and `𝔤_ℂ`-actions), and `isStable_levelFixed`
  (`levelFixed M U` is stable under `K_c` and `𝔤_ℂ` when `M` is).
* `exists_isIrreducible_isAdmissible_of_le hr …`: let `M ≤ 𝒜(GG)` be
  nonzero and stable under `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`; suppose that every
  `k ∈ K_∞` acts on `M` as some `k₀ ∈ K_c`, that `levelFixed M U` is
  `K_c`-admissible (`PlaceComponent.IsAdmissible`) for every open `U`, and
  that every subspace `N ≤ M` stable under `K_c`, `𝔤_ℂ` and `GG(𝔸_f)` is `0`
  or `M`. Then there is `W ≤ M` with
  `PlaceComponent.IsIrreducible (D.automorphicKAction C) (D.automorphicLie C) W`
  and `PlaceComponent.IsAdmissible (D.automorphicKAction C) W`.
* `exists_isIrreducible_isAdmissible_automorphicFormsRealization`: in the
  setting above with `0 < N` for the size `N` of `rho`, there are a linear
  map `Ψ : V ⊓ canonicalL2FiniteSubmodule hG K₀ → 𝒜(GG)` and a subspace
  `W ≤ 𝒜(GG)` such that:
  1. `Ψ` is injective;
  2. every finite vector `w` is represented almost everywhere by `Ψ w`: for
     almost every `q ∈ A_G GG(ℚ) \ GG(𝔸)` (canonical measure), `w(q)` equals
     `Ψ w` evaluated at the image in `GG(ℝ) × GG(𝔸_f)` of a representative of
     `q` (`D.adelicPointsContinuousEquiv q.out`);
  3. finite-adelic equivariance: for every `h ∈ GG(𝔸_f)` and every finite
     vector `w` there is a finite vector `y` equal in `L²` to the right
     translate of `w` by `h` (viewed in `GG(𝔸)`) with
     `Ψ y = D.automorphicFiniteAction C h (Ψ w)`;
  4. `range Ψ` is stable under the actions of `K_∞`
     (`automorphicKAction`), of `𝔤_ℂ` (`automorphicLie`) and of `GG(𝔸_f)`
     (`automorphicFiniteAction`);
  5. `W ≤ range Ψ`, and `W` is irreducible and admissible for the actions of
     `K_∞` and `𝔤_ℂ`
     (`PlaceComponent.IsIrreducible (D.automorphicKAction C) (D.automorphicLie C) W`
     and `PlaceComponent.IsAdmissible (D.automorphicKAction C) W`).

Here `PlaceComponent.IsIrreducible κ π W` (from
`Langlands.Automorphic.CuspidalArchimedeanPlaceComponent`) says that `W` is
nonzero, stable, and has no stable subspaces other than `0` and `W`, and
`PlaceComponent.IsAdmissible κ W` says that for every continuous matrix
representation `τ` of the group, the `τ`-intertwiners into `W` form a
finite-dimensional space.

## Proof

*Realization with Lie derivatives.* The proof of
`exists_automorphicFormsRealization` is repeated; its enveloping-algebra
clause, applied to `ι(x)` with `envelopingEquiv (ι x) = ι(1 ⊗ X)`
(`envelopingEquiv_ι`), gives a finite vector `y` equal in `L²` to the action
of `ι(1 ⊗ X)` on `w`, which is `lieDerivative … X w`
(`SmoothVectorEnveloping.envelopingAction_ι_tmul`).

*Continuity and finiteness.* On the finite-dimensional span of the
`K_∞`-translates of `φ`, a linear form factors through finitely many point
evaluations (`exists_finset_linearMap_eq` of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicGKModule`), and point values
are continuous (`continuous_automorphicKAction_apply`). The span of the
translates is a finite-dimensional `K_c`-stable subspace containing `φ`.

*Abstract criterion.* `K_c` is compact (it is a maximal compact subgroup,
`archimedeanCompact_isMaximalCompact`). Choose `x₀ ≠ 0` in `M` and an open
`U ≤ GG(𝔸_f)` fixing it. By `PlaceComponent.exists_not_mem_freeSet` there is
a continuous matrix representation `τ` of `K_c` such that `x₀` is not
`τ`-free. The `τ`-free vectors form a subspace preserved by `K_c`, `𝔤_ℂ` and
every operator commuting with both, in particular by `GG(𝔸_f)`
(`freeSet_compact`, `freeSet_lie`, `freeSet_map`); their intersection with
`M` is a proper stable subspace, hence `0`. So every nonzero stable `N ≤ M`
has a nonzero `τ`-intertwiner: a nonzero `x ∈ N` is not free, and its stable
hull lies in `N`. The Library's minimal-multiplicity argument
(`PlaceComponent.exists_isIrreducible_isAdmissible`) applied to
`levelFixed M U` gives `W` irreducible and admissible for `K_c` and `𝔤_ℂ`.
Since `K_∞` acts on `M` through `K_c`, `W` is `K_∞`-stable; a
`(K_∞, 𝔤_ℂ)`-stable subspace is `(K_c, 𝔤_ℂ)`-stable, which gives
irreducibility; and `K_∞`-intertwiners from `τ` are `K_c`-intertwiners from
the restriction of `τ`, which gives admissibility.

*The hypotheses for `M = range Ψ`.*

- `M ≠ 0`: the finite vectors of `V` are dense in `V`
  (`subset_closure_canonicalL2FiniteVectors`) and `V ≠ 0`.
- `K_∞` acts through `K_c`: every `k ∈ K_∞` is `k₀ t` with `k₀ ∈ K_c` and `t`
  a positive real scalar (`exists_archimedeanCompact_mul_realScalar`), and
  `Ψ w` is invariant under positive real scalars because its pullback is left
  invariant under `A_G GG(ℚ)`
  (`apply_mul_realScalar_eq_of_isLeftInvariantUnder`).
- Admissibility of `levelFixed M U`: write a `τ`-intertwiner `T` into
  `levelFixed M U` as the tuple of finite vectors `Ψ⁻¹(T eᵢ)`. By the
  compatibility clauses of `Ψ` this tuple is fixed by the preimage of `U` in
  `GG(𝔸_f)` and transforms under the archimedean part of `K₀` by `τ`; the
  Library's `adelicL2CuspidalJointAdmissibility` (with `parabolicDynamic` and
  cuspidality of `V` from `canonicalFullAEL2CuspidalSubmodule_eq_top`) says
  that such tuples form a finite-dimensional space. The map `T ↦ (Ψ⁻¹(T eᵢ))ᵢ`
  is linear and injective.
- Irreducibility: for `N ≤ M` stable under `K_c`, `𝔤_ℂ` and `GG(𝔸_f)`, the
  `L²` vectors `w` with `Ψ w ∈ N` form a subspace of the finite vectors stable
  under the archimedean part of `K₀`, under `GG(𝔸_f)` and under the `L²` Lie
  derivatives, by the compatibility clauses of `Ψ` and the Lie clause above.
  The Library's `adelicL2CuspidalAlgebraicIrreducibility` makes it `0` or all
  finite vectors, so `N = 0` or `N = M`.
