# Kottwitz's isolating Hecke function on the Harris CM tower

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. The module states
the first of Kottwitz's two steps towards (5.5) on the Harris CM tower at the level `U`, for
`π_f` with a nonzero vector fixed by the level of `U`:

- `IsCMHarrisKottwitzIsolatingHeckeDatum`: Kottwitz's conditions on the Hecke function `f_∞`
  of §1;
- `CMHarrisKottwitzIsolatingHeckeFunctionStatement`: such a Hecke function exists on the
  tower and projects the Hecke–Galois traces onto the Hecke multiplicity spaces, degree by
  degree.

The module proves neither the existence nor the projection. It also defines the
Hecke-projected power-trace identity at a place, `CMHarrisKottwitzHeckeTraceAt`. It proves
(`cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt`) that, under the projection, this identity
gives the power-trace identity `CMHarrisKottwitzAtPlaceTrace` of
`HarrisTaylorCMKottwitzTraceIdentityInputs`. Nothing in the module involves a Kottwitz
polynomial at the chart places.

The parameter telescope (the data `D`, `C`, the geometric premises from `preservation` to
`htor`, the representability `q`, the coefficient field `K`, the representation `ρ` of the
similitude group on `W`, `existence`, `geometry`, `hRigid` and the small level `U`) and the
derived-category universes `wS` and `wR` are those of
`HarrisTaylorCMKottwitzPowerTraceReduction`, verbatim.

Kottwitz's route has two steps (R. E. Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992)). In §1 (printed p. 655) he
chooses `f_∞` in the Hecke algebra `ℋ_L` of `K`-bi-invariant `L`-valued functions. It acts
by `0` on every irreducible constituent of `H^i(S_K(ℂ), 𝓕)` other than those isomorphic to
`π_f^K` and by a nonzero scalar on these, and it is normalized by `tr π_f(f_∞) = 1`. He also
fixes a finite set `S_bad` of primes outside which conditions (a)–(c) hold (pp. 655–656);
(c) says that `f_∞` is `f^p` times the unit of the Hecke algebra of `K_p`. In §5 (printed
p. 661) he notes that `f_∞` was chosen so that
`tr(Φ_v^j; W(π_f)_λ) = tr(f_∞ × Φ_v^j; H_λ)`. Then (5.1)–(5.5) (pp. 661–663) compute
`tr(f_∞ × Φ_v^j; H_λ)`. This module states the first step. The second step is the
computation at the chart places, which uses the Kottwitz polynomial of the local component.

## Notation

- `KU` is the ordinary level `(inverseOpposite U.obj).subgroup` of `U`, a subgroup of
  `GG(A_f) = D.rationalInvolution.FiniteAdelicPoints`.
- `towerScalars(i, M)` is `cmHarrisLambdaTowerExtendScalars … lam i M`: the tower cohomology
  `H^i(S, W)_λ = colim_U H^i(S_U ×_F F̄, W)_λ` with scalars extended from `K_λ` to `M`, as
  an action of `Gal(F̄/F)` on a smooth representation of `GG(A_f)` over `M`.
- `towerFixed(i)` is `N^i_λ`, the space of vectors of `towerScalars(i, K_λ)` fixed by `KU`.
  Under the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison`, it is the
  level cohomology `H^i(S_U ×_F F̄, W)_λ` (`cmHarrisLambdaTowerExtendScalarsFixedVectorsIso`).
- `heckeMultiplicity(i)` is `cmHarrisLambdaTowerHeckeMultiplicity … lam i K_λ τλ U` for
  `τλ = π_f ⊗_K K_λ`: the Hecke multiplicity space
  `W^i(π_f)_λ = Hom_{H(KU)}(τλ^{KU}, N^i_λ)` with `Gal(F̄/F)` acting by composition. This is
  Kottwitz's `W^i(π_f) ⊗ L_λ = Hom_{ℋ_L}(π_f^K, H^i) ⊗ L_λ` (p. 655).
- `frobAt(v)` is the element
  `localRestriction v (chosenClosureEmbedding (FinitePlace.embedding v)) (geometricFrobeniusLift v)`
  of `Gal(F̄/F)`: the chosen geometric Frobenius lift at the place `v` of `F`, restricted
  along the chosen closure embedding. Its action on an action `X` of `Gal(F̄/F)` is
  `DecompositionGroupAction.geometricFrobenius … X …` by definition.

## Linear combinations of double cosets

- `levelHeckeCombination Kc R s c` is `∑_{g ∈ s} c(g) [K_c g K_c]` in the Hecke algebra
  `LevelHeckeAlgebra R Kc.subgroup` of the compact open subgroup `K_c`. Here `s` is a finite
  set of elements, the coefficients `c` lie in a commutative ring `k`, and `R` is a
  `k`-algebra. The coefficients are mapped to `R` by `algebraMap k R`, and `[K_c g K_c]` is
  `doubleCoset Kc g`. Every element of the Hecke algebra over `k` has this form, because its
  support is a finite union of double cosets. For a `k`-algebra `R` the element over `R` is
  the image of the element over `k` under extension of scalars. Kottwitz's `f_∞ ∈ ℋ_L` is an
  element over the coefficient field (`k = K`). Its actions on `λ`-adic and complex spaces
  are those of its images over `K_λ` and over larger fields.
- `action_ρ_pow_asHom_hom`: for an action `X` of a monoid on a module, the action of `γ^k`
  is the `k`-th power of the action of `γ` (induction on `k`).

## The Hecke–Galois trace

`cmHarrisTowerFixedHeckeGaloisTrace … U ℓ lam i s c γ` is `tr_{K_λ}(h_λ ∘ γ | N^i_λ)`: the
trace over `K_λ` of the action of `γ ∈ Gal(F̄/F)` on `N^i_λ` followed by the action of
`h_λ = levelHeckeCombination (inverseOpposite U.obj) K_λ s c` on the fixed vectors. The
action of `γ` is `fixedVectorsHeckeMap KU (ρ γ)`, restricted to `K_λ`-linear maps, and the
action of `h_λ` is `LevelHecke.instModuleFixedVectors`, made `K_λ`-linear by
`DistribSMul.toLinearMap`. Under the fixed-vector comparison this is Kottwitz's
`tr(f_∞ × γ; H^i_λ)` (p. 661). Lean's `LinearMap.trace` is `0` on a module that is not
finite free. So each statement that uses this trace carries the finiteness of `N^i_λ`:
`CMHarrisKottwitzIsolatingHeckeFunctionStatement` concludes it in every degree, and
`CMHarrisKottwitzHeckeTraceAt` asserts it in the degrees `i ≤ 2(n − 1)` that it traces.

## The isolating Hecke function

`IsCMHarrisKottwitzIsolatingHeckeDatum … U πf s c S₁` concerns
`h = ∑_{g ∈ s} c(g) [K_U g K_U]` with `c` valued in `K` and a finite set `S₁` of primes. It
says:

1. (trace) the trace over `K` of `h` on `π_f^{KU}` (`fixedVectors πf KU`) is `1`;
2. (unit outside `S₁`) for every prime `p ∉ S₁` and every `g ∈ s`, the `p`-component
   `D.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g` lies in the image of `KU`
   under that map;
3. (isolation) take any `ℓ`, both derived-category instance families, any place `λ` of `K`
   above `ℓ` and any degree `i`. Take any field `M` that is an algebra over `K` and over
   `K_λ` compatibly (`IsScalarTower K K_λ M`). Take any representation `τ'` of `GG(A_f)` over
   `M` that is admissible (`Langlands.IsAdmissible`) and irreducible and is not isomorphic to
   `π_f ⊗_K M` (`IsEmpty (τ'.Equiv …)`). If its Hecke multiplicity space
   `cmHarrisLambdaTowerHeckeMultiplicity … lam i M τ' U`, that is
   `Hom_{H(KU)}(τ'^{KU}, towerScalars(i, M)^{KU})`, is nontrivial, then the element
   `levelHeckeCombination (inverseOpposite U.obj) M s c` acts by `0` on `τ'^{KU}`.

Relation to Kottwitz's conditions (pp. 655–656):

- Clause 1 is his normalization `tr π_f(f_∞) = 1`.
- Clause 3 is his requirement that `f_∞` act by `0` on the irreducible constituents of the
  cohomology not isomorphic to `π_f^K`, stated on the tower. An irreducible admissible `τ'`
  with nonzero Hecke multiplicity has `τ'^{KU}` among the irreducible Hecke submodules of
  `N^i_λ ⊗ M`. The fields `M` range over all fields above `K_λ`. This includes the
  constituents over `ℂ` (for an embedding `K_λ → ℂ`), which Kottwitz reaches through
  Matsushima's formula and the comparison of `λ`-adic and Betti cohomology.
- Clause 2 is the part of his condition (c) on the function. Suppose `KU` is the product
  `K_p K^p` of condition (b). A double coset `K_U g K_U` with `g_p ∈ K_p` is then
  `[K^p g^p K^p] ⊗ [K_p]`, so clause 2 says that `h` is `h^p` times the unit of the Hecke
  algebra of `K_p`. The finite set `S₁` exists for every `h`, because `s` is finite and the
  `p`-component of an element of `GG(A_f)` lies in that of `KU` for almost all `p`.
- Kottwitz also asks that `f_∞` act on `π_f^K` by a scalar. The datum asks only for trace `1`,
  which is all that the trace identities use.

## `CMHarrisKottwitzIsolatingHeckeFunctionStatement`

Assume the following, which are the hypotheses of Kottwitz's trace identity on the tower in
`HarrisTaylorCMKottwitzTraceIdentityInputs`, together with `π_f^{KU} ≠ 0`:

- every nonzero element of `A` is a unit;
- `3 ≤ n`, or there is a real place other than the distinguished one;
- `ρ` is irreducible over `K̄`;
- `π_f` is an admissible representation of `GG(A_f)` over `K`, irreducible over `K̄`, and
  `π_f^{KU} ≠ 0`.

Then there are `s`, `c : GG(A_f) → K` and a finite set `S₁` of primes with
`IsCMHarrisKottwitzIsolatingHeckeDatum … U πf s c S₁`. Moreover, for every `ℓ`, both
derived-category instance families, every `λ` above `ℓ` and every degree `i`:

- `N^i_λ` is a finite `K_λ`-module;
- `W^i(π_f)_λ` is a finite `K_λ`-module;
- for every `γ ∈ Gal(F̄/F)`,
  `cmHarrisTowerFixedHeckeGaloisTrace … i s c γ = tr_{K_λ}(γ | W^i(π_f)_λ)`.

Origin. This is Kottwitz's choice of `f_∞` (p. 655, conditions (a)–(c) on pp. 655–656). It
is also his remark on p. 661 that `f_∞` "was chosen so that `tr(Φ^j; W(π_f)_λ) = tr(f_∞ ×
Φ^j; H_λ)`", here degree by degree, for every `γ` and at the level of the tower. The
mathematical argument:

- *Finiteness.* Under the fixed-vector comparison (Harris–Taylor III.2, the proposition
  `CMHarrisLambdaTowerFixedVectorComparison`), `N^i_λ` is the `λ`-adic cohomology of the
  proper smooth variety `S_U ×_F F̄` (`A` is a division algebra). This cohomology is
  finite-dimensional. So is the space of Hecke maps out of the finite-dimensional
  `τλ^{KU}` (admissibility).
- *A finite-dimensional Hecke algebra over `K`.* The comparison of `λ`-adic and Betti
  cohomology is compatible with the Hecke action. It gives `N^i_λ ≅ H^i_B ⊗_K K_λ` for the
  Betti cohomology `H^i_B` of `S_U(ℂ)` with coefficients in the local system of `W`. This is
  a finite-dimensional `K`-space with an action of the Hecke algebra over `K` (Kottwitz,
  p. 655: `ℋ_L` acts on `H^i(S_K(ℂ), 𝓕)`). So the Hecke algebra over `K` acts on
  `π_f^{KU}` and on every `N^i_λ` through one finite-dimensional `K`-algebra `B`, its image
  in `End_K(π_f^{KU} ⊕ ⨁_i H^i_B)`. This is why the coefficients of `h` can be taken in `K`,
  uniformly in `λ`.
- *Existence of `h`.* `π_f^{KU}` is a simple `B`-module. It is absolutely simple because
  `π_f` is irreducible over `K̄`, so `B / rad B` has a simple factor `End_K(π_f^{KU})`. Take
  an element of `B / rad B` with trace `1` in this factor and `0` in the others, and lift it
  to the Hecke algebra over `K`. The lift satisfies clause 1. It also satisfies clause 3.
  Let `τ'` over `M` be irreducible admissible with nonzero Hecke multiplicity. Then
  `τ'^{KU}` is a simple Hecke module embedded in
  `towerScalars(i, M)^{KU} = N^i_λ ⊗_{K_λ} M`. So it is a simple module over `B ⊗ M` on
  which `rad B ⊗ M` acts by `0`, that is, a module over one simple factor of
  `(B / rad B) ⊗ M`. Suppose that factor is the one of `π_f`. Then
  `τ'^{KU} ≅ π_f^{KU} ⊗ M` and `τ' ≅ π_f ⊗ M`, because an irreducible smooth representation
  with nonzero `KU`-fixed vectors is determined by its Hecke module of `KU`-fixed vectors.
  Otherwise `h` acts on `τ'^{KU}` by `0`. Clause 2 holds for some finite `S₁` (see above).
- *Projection.* `A` is a division algebra, so `S_U` is compact. Matsushima's formula
  (Borel–Wallach VII.5.2, as quoted by Kottwitz on p. 655) then shows that the Hecke module
  `N^i_λ ⊗ ℂ` is semisimple, hence so is `N^i_λ`. As a Hecke module with the commuting
  Galois action, `N^i_λ` is the sum of its isotypic parts, and `γ` preserves each part.
  Each simple Hecke submodule `σ` is `τ'^{KU}` for an irreducible admissible `τ'` occurring
  in the tower. By clause 3, `h` acts by `0` on the parts other than that of
  `π_f^{KU} ⊗ K_λ`. That part is `(π_f^{KU} ⊗ K_λ) ⊗ W^i(π_f)_λ`, with `h ∘ γ` acting as
  `h ⊗ γ`. By clause 1 the trace of `h ∘ γ` is therefore
  `tr(h | π_f^{KU}) · tr(γ | W^i(π_f)_λ) = tr(γ | W^i(π_f)_λ)`.

## `CMHarrisKottwitzHeckeTraceAt`

`CMHarrisKottwitzHeckeTraceAt … U ℓ lam s c v a P` takes a place `v` of `F`, an integer `a`
and `P ∈ K[X]`. It says:

- `N^i_λ` is a finite `K_λ`-module for every `i ≤ 2(n − 1)`;
- there are a ring map `j : K_λ → ℂ` and `N` such that for all `k ≥ N`

  `∑_{i = 0}^{2(n - 1)} (-1)^i j(tr(h_λ ∘ frobAt(v)^k | N^i_λ)) = a · ∑_{roots z of P} z^k`.

The right side is `rootPowerSum` of the image of `P` in `ℂ[X]` under
`j ∘ algebraMap K K_λ`, with roots counted with multiplicity. The range of degrees is
`Fin (2 * (n - 1) + 1)`, as in `CMHarrisKottwitzAtPlaceTrace`. This is the range
`0 ≤ i ≤ 2 dim S_K` of Kottwitz's virtual representations `W(π_f)_λ` and `H_λ` (p. 661).
For Kottwitz's `f_∞` and `P = P(π_p, E_v)` this is (5.5) at `v` (pp. 661–663).

## From the Hecke-projected identity to the power-trace identity

`cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt` assumes `λ`, `π_f`, `s` and `c` such that, in
every degree `i`:

- `W^i(π_f)_λ` is a finite `K_λ`-module;
- `cmHarrisTowerFixedHeckeGaloisTrace … i s c γ = tr_{K_λ}(γ | W^i(π_f)_λ)` for every `γ`.

Then `CMHarrisKottwitzHeckeTraceAt` at `v` with `a` and `P` implies
`CMHarrisKottwitzAtPlaceTrace` at `v` with `a` and `P`.

The witnesses are:

- the embedding `j` and the bound `N` of the hypothesis;
- the spaces `M i = W^i(π_f)_λ`;
- the automorphisms `T i` given by the action of `frobAt(v)`
  (`(ρAut (frobAt v)).asIso.toLinearEquiv`);
- in every degree, the identity of `W^i(π_f)_λ`, which intertwines `T i` with
  `DecompositionGroupAction.geometricFrobenius` at `v` by definition.

For the trace identity, `complexPowerTrace j (T i) k` is `j(tr(T_i^k))`. By
`action_ρ_pow_asHom_hom`, `T_i^k` is the action of `frobAt(v)^k`. Its trace is
`cmHarrisTowerFixedHeckeGaloisTrace … i s c (frobAt(v)^k)` by the hypothesis. So the two
alternating sums agree term by term. The finiteness clause of `CMHarrisKottwitzHeckeTraceAt`
is not used.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799` (PDF page = printed
page − 652). §1, printed p. 655: `ℋ_L`, `W^i(π_f) = Hom_{ℋ_L}(π_f^K, H^i)`, Matsushima's
formula, and the choice and normalization of `f_∞`. Pp. 655–656: conditions (a)–(c) and
`S_bad`. §5, printed p. 661: the choice of `f_∞` giving
`tr(Φ^j; W(π_f)_λ) = tr(f_∞ × Φ^j; H_λ)`. Pp. 661–663: (5.1)–(5.5) and the range of
degrees.
