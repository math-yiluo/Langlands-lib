# Normalized parabolic induction for linear real reductive groups

Module `Langlands.Representation.RealReductive.Induction`, namespace `Langlands.RealReductive`.
It fixes a linear real reductive group `R : RealReductiveGroup 𝔸 G` (module
`Langlands.Representation.RealReductive.Basic`), a parabolic pair `P : ParabolicPair R` with
split part `𝔞 = P.splitPart` (module `Langlands.Representation.RealReductive.Parabolic`), a
Hilbert representation `σ : HilbertRepresentation P.zeroLeviSubgroup` of `M = ⁰Z_G(A)` (module
`Langlands.Representation.RealReductive.Representation`) and `ν : P.ComplexDual`, a
complex-valued real-linear form `𝔞 →ₗ[ℝ] ℂ` (equivalently, a complex-linear form on the
complexification of `𝔞`). It defines the spaces and the action of the normalized parabolically induced
representation

  `Ind_{P_A}^G(σ ⊗ e^ν ⊗ 1)`,  `P_A = MAN`,

following Knapp, *Representation Theory of Semisimple Groups* (1986), Ch. VII, §1, printed
pp. 167–169 (the induced picture (7.2) and the compact picture), and states as a `Prop` the two
facts, Knapp, printed p. 169 and Ch. VII, §2, (3), printed p. 170, that turn them into a
representation: restriction to `K` maps the Hilbert space onto the compact picture, and the
action is jointly continuous.
No definition assumes that `R` is of inner type or that `G` is connected.

Knapp's general setup (Ch. VII, §1, printed p. 168) is a linear connected reductive group
`G`, a parabolic subgroup `MAN` and an irreducible unitary representation `σ` of `M`. The
definitions here have a wider scope, which is the scope of this module and of its statement:
the group is a linear real reductive group in the sense of Wallach, *Real Reductive Groups I*
(1988), §2.1.1, printed p. 42, not necessarily connected; `σ` is any Hilbert representation of
`M`, not necessarily unitary or irreducible; and the inducing subgroup is `P_A = MAN` with
`M = P.zeroLeviSubgroup`, `A = exp 𝔞` and `N = exp 𝔫` for the nilradical `𝔫 = P.nilradical`.
Induction is from `P_A` and not from the normalizer of the parabolic subalgebra (see the
example below). One further difference: Knapp completes the continuous covariant functions,
while `normalizedInductionSpace` completes the smooth ones; part 1 of the statement below says
that the result is the whole compact picture, which is Knapp's space.

Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs II*
(1990), §1.3, printed p. 198, work with `G` in Harish-Chandra's class and `δ` unitary. They
define the space `I_P^∞(δ, ν)` of smooth functions with `φ(g m a n) = a^{-ν-ρ_P} δ(m⁻¹) φ(g)`
and left translation, its Hilbert completion `I_P^2(δ, ν)`, which `normalizedInductionSpace`
models, and the subspace `I_P(δ, ν)` of `K`-finite vectors of `I_P^∞(δ, ν)`; they use the
restrictions to `K`, a space independent of `ν`, as the compact model.

## Normalized Haar measure on `K`

- `RealReductiveGroup.secondCountableTopology` (theorem): `G` is second countable, since
  `R.toUnits` identifies `G` with a subgroup of the units of the finite-dimensional real
  algebra `𝔸` (`R.rangeEquiv` and `Langlands.LinearLieGroup.secondCountableTopology_subgroup`).
- Instances: the maximal compact subgroup `K = R.maximalCompact` is second countable and a
  compact space (from `R.isMaximalCompact`, module
  `Langlands.Representation.RealReductive.MaximalCompactProof`).
- `RealReductiveGroup.maximalCompactMeasurableSpace`: the Borel σ-algebra of `K`, and
  `maximalCompactBorelSpace`, the proof that it is Borel. Both are declared as local instances
  in this module, not as global instances.
- `RealReductiveGroup.maximalCompactHaar`: the normalized Haar measure `dk` of `K`, Mathlib's
  `Measure.haarMeasure ⊤`. The module proves that it is a Haar measure, that `K` has measure
  `1` (`IsProbabilityMeasure`) and that it is right invariant (`IsMulRightInvariant`, from
  Mathlib's modular character, which is trivial on a compact group), so right translation by
  `k ∈ K` preserves it (`measurePreserving_mul_right_maximalCompactHaar`).

## Smooth vectors and the left translation action

The module `Langlands.Representation.RealReductive.SmoothInduction` defines the smooth vectors
of induced representations on a group `Gcov` with a homomorphism `p : Gcov →* G`. Here
`p = MonoidHom.id G`.

- `ParabolicPair.coverMIdHom`: at the identity covering `M̃ = p⁻¹(M)` is `M`; this is the
  inclusion `P.coverM (MonoidHom.id G) →* P.zeroLeviSubgroup`.
- `ParabolicPair.coverA_id_zero`: the lift `P.coverA (MonoidHom.id G) 0` of `exp 0` is `1`.
- `ParabolicPair.idCoverRep P σ`: the action of `σ` read on `M̃`, `σ.action ∘ coverMIdHom`.
- `ParabolicPair.normalizedInductionSmooth P σ ν : Submodule ℂ (G → σ.Space)`: by definition
  `P.inducedSmooth (MonoidHom.id G) (P.idCoverRep σ) ν`. These are the functions
  `F : G → σ.Space` that are smooth along the one-parameter subgroups `t ↦ exp(tX)`, `X ∈ 𝔤`
  (`IsSmoothAlong`), and satisfy the covariance of Knapp (7.2):

  `F(g m a n) = a^{-(ν + ρ_P)} σ(m)⁻¹ F(g)`,  `m ∈ M`, `a = exp X ∈ A`, `n ∈ N`,

  with `a^{-(ν+ρ_P)} = exp(-(ν(X) + ρ_P(X)))` and `ρ_P = P.rho`.
- `ParabolicPair.normalizedInductionCompactSmooth P σ`: by definition
  `P.compactSmooth (MonoidHom.id G) (P.idCoverRep σ)`, the smooth functions `f` on `K` with
  `f(k m) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`, the covariance of Knapp's compact picture (printed
  p. 169). It does not depend on `ν`. The restrictions to `K` of the smooth vectors lie in it;
  it may be larger than the space of these restrictions.
- Proved properties of a smooth vector `F`: it is continuous
  (`continuous_of_mem_normalizedInductionSmooth`), it satisfies `F(g m) = σ(m)⁻¹ F(g)` for
  `m ∈ M` (`apply_mul_of_mem_normalizedInductionSmooth`, the covariance at `a = 1`, `n = 1`),
  and its left translates `x ↦ F(g⁻¹ x)` are smooth vectors
  (`translate_mem_normalizedInductionSmooth`).
- `ParabolicPair.normalizedInductionTranslation P σ ν : G →* (smooth vectors →ₗ[ℂ] smooth
  vectors)`: the action `(g F)(x) = F(g⁻¹ x)` of Knapp, printed p. 168
  (`normalizedInductionTranslation_apply`). It is a group homomorphism into the linear maps of
  the smooth vectors; no continuity is claimed for it here.

## The Hilbert space and the compact picture

The norm of Knapp (7.2) is `‖F‖² = ∫_K ‖F(k)‖² dk` for the normalized Haar measure.

- `ParabolicPair.normalizedInductionCompactRestriction` and
  `ParabolicPair.normalizedInductionRestrict`: the restriction `F ↦ F|_K` of a smooth vector,
  as a continuous function on `K` and as an element of `L²(K, σ.Space)` (Mathlib's
  `Lp σ.Space 2 R.maximalCompactHaar`). The norm of `F|_K` in `L²(K, σ.Space)` is the norm of
  (7.2). The restriction agrees almost everywhere with `k ↦ F(k)`
  (`coeFn_normalizedInductionRestrict`).
- `ParabolicPair.normalizedInductionSpace P σ ν`: the closure in `L²(K, σ.Space)` of the
  restrictions of the smooth vectors, a closed subspace, hence a Hilbert space (the module
  gives its `CompleteSpace` instance). It is the completion of the smooth vectors in the norm
  (7.2). That the restriction to `K` is injective on smooth vectors, so that (7.2) is a norm
  and not only a seminorm, follows from `G = K P_A` (Iwasawa decomposition); the definition
  does not need it, and the module does not prove it.
- `ParabolicPair.normalizedInductionEmbed`: the map from the smooth vectors to this space;
  its range is dense (`denseRange_normalizedInductionEmbed`).
- `ParabolicPair.normalizedInductionCompact P σ`: the compact picture (Knapp, printed p. 169),
  the closed subspace of `L²(K, σ.Space)` of the `f` with `f(k m) = σ(m)⁻¹ f(k)` for almost
  every `k ∈ K`, for every `m ∈ K ∩ M` (`mem_normalizedInductionCompact_iff`). It is defined
  as the intersection over `m ∈ K ∩ M` of the kernels of the bounded operators
  `f ↦ f(· m) − σ(m)⁻¹ f`, so it is closed (`isClosed_normalizedInductionCompact`) and
  complete. It does not depend on `ν`.
- `normalizedInductionRestrict_mem_compact` and `normalizedInductionSpace_le_compact`: the
  restrictions of the smooth vectors, and hence the whole Hilbert space, lie in the compact
  picture.
- `ParabolicPair.normalizedInductionToCompact P σ ν`: the identification with the compact
  picture by restriction to `K`, as a linear isometry from `normalizedInductionSpace P σ ν`
  into `normalizedInductionCompact P σ`. That it is onto is part 1 of the statement below.

## The statement

`NormalizedInductionStatement : Prop` says that for every `R`, `P`, `σ` and `ν`:

1. `P.normalizedInductionSpace σ ν = P.normalizedInductionCompact σ`: the restrictions of the
   smooth vectors are dense in the compact picture, so the isometry
   `normalizedInductionToCompact` is onto (Knapp, printed p. 169, where the continuous
   `F : K → σ.Space` with `F(k m) = σ(m)⁻¹ F(k)` for `m ∈ K ∩ M` form a dense subspace of
   the compact picture);
2. there is a homomorphism `π : G →* (normalizedInductionSpace P σ ν →L[ℂ]
   normalizedInductionSpace P σ ν)` that is jointly continuous
   (`Langlands.Archimedean.IsContinuousRepresentation`) and agrees with the left translation
   action on the smooth vectors: `π g (embed F) = embed (g F)` (Knapp, Ch. VII, §2, (3),
   printed p. 170, for a linear connected reductive group and an irreducible unitary `σ`).
   Since the smooth vectors are dense, such a `π` is unique.

The classical proof of both parts uses the decomposition `G = K P_A = K M A N`, which also
gives `K ∩ P_A = K ∩ M`. Write `x = κ(x) μ(x) exp(H(x)) n` with `κ(x) ∈ K`, `μ(x) ∈ M`,
`H(x) ∈ 𝔞` and `n ∈ N`; here `κ(x)` is determined only up to right multiplication by
`K ∩ M`. Knapp bounds `‖g F‖` (Ch. VII, §2, (3), printed p. 170) with the change of variables
(7.4) of §2, (2):

  `∫_K e^{-2ρ H(g⁻¹ k)} f(κ(g⁻¹ k)) dk = ∫_K f(k) dk`

for continuous functions `f` on `K` that are right invariant under `K ∩ M`, applied to
`f(k) = ‖F(k)‖²`. This `f` is right `K ∩ M`-invariant when `σ` is unitary, but not in
general. For a Hilbert representation `σ` that is not unitary, one can first replace the norm
of `σ.Space` by the averaged norm `‖v‖'² = ∫_{K ∩ M} ‖σ(m) v‖² dm`. It is equivalent to the
original norm, since `σ` is uniformly bounded on the compact group `K ∩ M` (uniform
boundedness principle), so it defines an equivalent norm on `L²(K, σ.Space)`. It is invariant
under `σ(K ∩ M)`, so `k ↦ ‖F(k)‖'²` is right `K ∩ M`-invariant and (7.4) applies to it. The
resulting bound also involves the operator norms of `σ(μ(g⁻¹ k))⁻¹`, which are bounded because
`μ(g⁻¹ k)` can be chosen in a compact subset of `M` for `k ∈ K`. Part 1 also uses the density
of smooth functions. The module states these facts and does not prove them. The normalized induced representation
`normalizedInduction P σ ν : HilbertRepresentation G`, with space
`normalizedInductionSpace P σ ν` and action `π`, needs the extension of part 2; this module
does not construct it.

## Example: `P_A ≠ P`

Let `J = [[0,1],[1,0]]` and let `G ⊆ GL₂(ℝ)` be the real points of the orthogonal group of the
form `J`, with `† = transpose`: `G` consists of `d(t) = diag(t, t⁻¹)` and `J d(t)`, `t ∈ ℝˣ`
(the group of §1.7 of the design note `notes/representation/real-reductive-groups-design.md`).
Its Lie algebra `ℝ·diag(1, −1)` is abelian and is itself a parabolic subalgebra, with `𝔞` the
whole Lie algebra. So `P = G`, `N = 1` and `ρ_P = 0`. Here `A = {d(t) : t > 0}`,
`Z_G(A) = M A` is the diagonal subgroup `{d(t) : t ∈ ℝˣ}`, `M = {d(±1)}`, and `P_A = MAN` is
the diagonal subgroup, of index two in `G`, since it does not contain `J`. Also
`K = {d(±1), J d(±1)}` and `K ∩ M = M`.

For the trivial representation `σ` of `M` and `ν = 0`, the covariance says `F(g p) = F(g)` for
`p ∈ P_A`, so the smooth vectors are the functions on the two-point space `G/P_A`, and the
compact picture is the space of functions on the two-point space `K/(K ∩ M)`. The induced
representation is two-dimensional: `J` exchanges the two cosets. Induction from `P = G`
would give the one-dimensional trivial representation.
