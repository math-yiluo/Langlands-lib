# Convergence on the strict tempered chamber

`Langlands.Plancherel.TemperedIntertwiningStatement` states Proposition IV.2.1
of J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d’après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), p. 284. It uses
I.1 (pp. 238–240) for unramified characters, III.2 (p. 265) for temperedness
and IV.1 (pp. 277–278) for the integral. This module proves comparisons of
the conventions and states the convergence assertion.

## The groups and the Levi

The field is an arbitrary nonarchimedean local field. The ambient group
scheme is connected reductive. We use two `ParabolicRootPresentation`s,
including their actual maximal split tori, standard presentations and
realization data. Each parabolic can use its own standard presentation.
The maps of the specified Levi into the ambient group coincide and `a`
embeds its split component. The radicals are supplied geometric unipotent
radicals. For the root test we also take a representative `q` of the
opposite of the target dynamic parabolic, with radical `v`. These choices
concern subgroup functors on all test schemes. We require the affine and
local finite type instances for the Levi and a finite enumeration of the
source relative Weyl group.

Evaluation of the images at the identity test gives literal point subgroups.
The two semidirect decompositions share `parabolicLeviPointSubgroup p l`.
We carry closedness of the two radicals, a special vertex compact open `K`
for the source maximal split torus and generic cocharacter, an Iwasawa
factorization `G = P K`, a semistandard Levi compact trace and a closed
matrix embedding of positive dimension. These are structural choices.
In particular, the compact trace supplies a reductive scheme model of
the actual Levi, the trace of `K`, and its minimal-parabolic Iwasawa data.

`temperedOppositeIndex` applies `SemistandardSpectralIndex.ofCocharacter`
to the image in the maximal split torus of the **negative** of the source
cocharacter. This auxiliary opposite is attached to the source regardless
of the target. `temperedOppositeIndex_levi` proves equality of its Levi
with the supplied literal subgroup by composing the split-component
inclusion and using `levi_eq_neg_splitComponentCocharacter`.

For the admissible finite-length smooth complex representation `π`, the
hypothesis `HasTemperedCoefficients` allows independent real exponents
and constants for every vector and smooth dual vector. The bound is

\[
 |\ell(\pi(m)v)|\le C\,\Xi^M(m)(1+\sigma(m))^d .
\]

Here `σ` is the logarithmic height from the ambient embedding, and `Ξ`
is `LeviModel.literalXi` transported by the equality just proved.
`temperedOppositeIndex_tempered_iff` identifies this condition with
`IsRationalTempered` for the pullback along the Levi model's point
homeomorphism followed by the subgroup equality. It uses the evaluation
law for `literalXi`, `rationalHeight_restrict_semistandardLevi` and
transport of the coefficient inequality and smooth dual in both directions.

## Character and root conventions

`parabolicLeviRationalNormCharacters r` uses every rational character of
the specified Levi, transported by `parabolicLeviPointHomeomorph r`.
Thus `χ` kills the intersection of their norm kernels. On the split
component we evaluate it through `parabolicSplitComponentPointHom r`,
whose ambient map is exactly that of `a ≫ l ≫ p`. By
`SplitTorus.pair_normalizedRealPart_tmul`, evaluation of the real part on a
cocharacter `c` is `−log ‖χ(c(ϖ))‖ / log q_F`, with the restriction map
understood. Indeed `|ϖ| = q_F⁻¹`, so `|ξ|^s` gives `Re(s) ⟨ξ,c⟩`.
This is the convention of I.1 (1), including the sign.

We take the Euclidean form `B` on the split-component character space
induced by orthogonal lifting to the ambient Weyl-invariant form.
`weylInducedCharacterForm_pos` supplies its positivity. For a root `α`,
write `β = 1 ⊗ α`. We use the coroot in the metric dual direction of `β`,
normalized by its value two on `β`, so evaluation at `x` is
`2 B(x,β) / B(β,β)`. Only its positive ray matters. The comparison
`mem_temperedIntertwiningRegion_iff` follows from `pos_corootEvaluation_iff`
and `mem_parabolicPointUnramifiedIntertwiningRegion`. The latter reads the
actual radical supports as positive pairing with the source cocharacter
and negative pairing with the target cocharacter. This gives every root
in `Σ(P) ∩ Σ(P̄′)`, including proportional roots. Consequently `C 0`
tests exactly strict positivity. There is no uniform positive lower bound
and the empty intersection gives no conditions.

## Action on sections

The twist `W` uses the actual open-kernel character on the literal Levi.
The measure `qν` is a Borel measure on `(U ∩ U′) \ U′` compatible in the
sense of `QuotientIntegration.IsCompatible` with the supplied regular
two-sided Haar measures on `U′` and the intersection. The statement
concludes squared modulus compatibility for the two normalized inductions
and `StandardIntertwining.domain h hU U'pt W qν = ⊤`. It also gives
`StandardIntertwining.HasIntegral` for every source section `f` with
output the evaluation of `fullSourceIntertwiner` on `f`. At every `g`
and for each smooth dual vector, the scalar integral of `ℓ(f(u′g))`
against this same `qν` converges absolutely and equals `ℓ((Jf)(g))`.
