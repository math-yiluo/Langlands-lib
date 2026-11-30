# Algebraic and Hilbert multiplicities of cuspidal representations

`Langlands.Global.AdelicL2CuspidalMultiplicityComparisonStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and an irreducible closed invariant subspace `V` of `L²([G])`
contained in the cuspidal subspace `S = canonicalFullAEL2CuspidalSubmodule`. It compares
two multiplicities of `V`. The algebraic one is the dimension of the space of
`(𝔤, K_∞) × G(𝔸_f)`-module maps from the finite vectors `V_fin` of `V` to the smooth finite
vectors of `S`. The Hilbert one is the dimension of the space of bounded
`G(𝔸_F)`-intertwiners from `V` to `S`. The statement says that the first space is
finite-dimensional, that the two dimensions are equal, and that restriction to `V_fin` is
a linear isomorphism from the second space onto the first.

## The two spaces of intertwiners

The module defines two subspaces of spaces of linear maps, for a complex normed space `E`.

- `Langlands.Archimedean.subspaceBoundedIntertwiners 𝒪 V S`, for a set `𝒪` of bounded
  operators on `E` and subspaces `V`, `S` of `E`, is the subspace of `V →L[ℂ] E` (bounded
  linear maps from `V` to `E`) consisting of the `T` with `T x ∈ S` for every `x`, and with
  `T x' = O (T x)` whenever `O ∈ 𝒪`, `x, x' ∈ V` and `x' = O x`. When `V` is invariant
  under every `O ∈ 𝒪`, the last condition says that `T` commutes with each `O` on `V`.
- `Langlands.Archimedean.subspaceSmoothIntertwiners I π 𝒪 A B`, for a group `G` that is a
  charted space for the model `I` on a real normed space `𝔤`, a representation `π` of `G`
  on `E` by bounded operators, a set `𝒪` of bounded operators and subspaces `A`, `B` of
  `E`, is the subspace of `A →ₗ[ℂ] E` (linear maps, no continuity) consisting of the `T`
  such that every `T x` is a smooth vector for `π` lying in `B`, `T x' = O (T x)` whenever
  `O ∈ 𝒪`, `x, x' ∈ A` and `x' = O x`, and `T x' = lieDerivative I π X (T x)` whenever
  `X ∈ 𝔤`, `x, x' ∈ A` and `x' = lieDerivative I π X x`.

`lieDerivative I π X v` is `mfderiv` of the orbit map `g ↦ π g v` at the identity applied
to `X`. Mathlib's `mfderiv` is zero when the map is not differentiable at the point; on
smooth vectors `lieDerivative I π X` is a genuine derivative and is complex linear
(`lieDerivative_add`, `lieDerivative_smul`). This is why the second space requires its
maps to take smooth values: the set of such maps is then closed under addition and scalar
multiplication.

## Hypotheses

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d` (`hsmooth`).
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion. The embedding `rho` and the integer `N` do not occur in
  the conclusion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of `G(F_∞)` into `G(𝔸_F)`.
- `V` is an irreducible closed invariant subspace
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
  representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`, and `V ≤ S`. `R` is
  the same representation by bounded operators (`canonicalL2BoundedRightAction`), and `π`
  its restriction to `G(F_∞)` along `ofInfinite`.

`smoothChartedSpace F G hsmooth` makes `G(F_∞)` a charted space modelled on the real
vector space `smoothModel F d`, and `I = 𝓘(ℝ, smoothModel F d)`; the smooth vectors and
the derivatives `lieDerivative I π X`, for `X` in `smoothModel F d`, are those of `π`.
`Fn = canonicalL2FiniteSubmodule hG K` is the space of finite vectors of `L²([G])`:
vectors whose `K_∞`-translates span a finite-dimensional space and which are fixed by some
open subgroup of `G(𝔸_f)`. The finite vectors of `V` are `V ⊓ Fn`, and those of `S` are
`S ⊓ Fn`. The set `𝒦` consists of the operators `R(k)` for `k ∈ K_∞` (acting through
`ofInfinite`) and `R(l)` for `l ∈ G(𝔸_f)` (acting through `ofFinite`).

## Conclusion

Put

- `HomAlg = subspaceSmoothIntertwiners I π 𝒦 (V ⊓ Fn) (S ⊓ Fn)`: the linear maps from
  `V_fin = V ⊓ Fn` to `L²([G])` with values in the smooth finite vectors of `S` that commute
  with `R(k)` for `k ∈ K_∞`, with `R(l)` for `l ∈ G(𝔸_f)` and with every
  `lieDerivative I π X`. Since `V_fin` is stable under these operators (for the derivatives
  by the smoothness and enveloping stability of finite vectors), these are the
  `(𝔤, K_∞) × G(𝔸_f)`-module maps from `V_fin` to the smooth finite vectors of `S`.
- `HomL2 = subspaceBoundedIntertwiners (Set.range R) V S`: the bounded linear maps from `V`
  to `L²([G])` with values in `S` that commute with every `R(a)`, `a ∈ G(𝔸_F)`.

Then:

1. `HomAlg` is finite-dimensional over `ℂ`;
2. `Module.finrank ℂ HomAlg = Module.finrank ℂ HomL2`;
3. there is a complex linear equivalence `e : HomL2 ≃ₗ[ℂ] HomAlg` such that `e T` is the
   restriction of `T` to `V ⊓ Fn` for every `T`: `(e T) x = T x` for `x ∈ V ⊓ Fn`, where on
   the right `x` is viewed in `V` through `Submodule.inclusion inf_le_left`.

The third clause implies the second, and with the first it gives that `HomL2` is
finite-dimensional as well.

## Source and derivation

Getz and Hahn, *An introduction to automorphic representations*, Theorem 6.5.3, printed
p. 169 (PDF p. 183), restated as Theorem 9.7.3, printed p. 265 (PDF p. 277), with proof on
printed pp. 265–267 (PDF pp. 277–279): if `(π, V)` is a discrete cuspidal automorphic
representation, then "the multiplicity of `(π, V_fin)` in `A_cusp(π)` is finite and equal
to the multiplicity of `(π, V)` in `L²_cusp(π)`". Here `L²_cusp(π)` is the `π`-isotypic
subspace of `L²_cusp([G])`; by Corollary 9.1.3 and (9.5), printed p. 241 (PDF p. 253), it
is a Hilbert direct sum `P_1 ⊕ … ⊕ P_m` of irreducible closed invariant subspaces, each
unitarily equivalent to `V`. `A_cusp(π)` is the sum of the irreducible
`(𝔤, K_∞) × G(𝔸_f)`-submodules of the space `A_cusp` of cuspidal automorphic forms that
are equivalent to `V_fin` (printed p. 169, PDF p. 183).

### Convention for automorphic forms

Getz and Hahn's automorphic forms and cusp forms (Definitions 6.3.3 and 6.5.1, printed
pp. 163 and 167, PDF pp. 177 and 181) are smooth functions in the sense of their (6.1),
printed p. 158 (PDF p. 172): elements of the algebraic tensor product of the smooth
functions on `G(F_∞)` with the locally constant functions on `G(𝔸_f)`, that is, finite sums
of products `φ_∞ ⊗ φ^∞`. Read literally, this carrier has no nonzero cusp forms as soon as
`G` has a proper parabolic `F`-subgroup. The Library note
`notes/automorphic/getz-hahn-literal-tensor-boundary.md` shows that a left
`G(F)`-invariant function of this form is left invariant under `N(𝔸_F)` for the unipotent
radical `N` of every proper parabolic `F`-subgroup, so that its constant term along such
a subgroup is the function itself. For `GL_2` over `ℚ` the cuspidal subspace of
`L²([G])` is not zero; it contains the adelic lift of Ramanujan's `Δ` (Proposition 6.7.2
and Theorem 6.8.1, printed pp. 177 and 179, PDF pp. 191 and 193). For an irreducible
summand `V` of it, the literal `A_cusp(π)` is zero while `L²_cusp(π)` is not, so the
multiplicity statement fails for the literal carrier.

The statement therefore uses the convention of Borel and Jacquet, *Automorphic forms and
automorphic representations* (1979), §§4.1–4.2, printed pp. 194–195 (PDF pp. 189–190),
which the Library statement `GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement`
also uses. A function on `G(𝔸_F) = G(F_∞) × G(𝔸_f)` is smooth if it is continuous, `C^∞`
in the archimedean variable for each fixed finite variable and locally constant in the
finite variable for each fixed archimedean variable (§4.1). An automorphic form is a
smooth function that is left `G(F)`-invariant, right invariant under one compact open
subgroup of `G(𝔸_f)` and `K_∞`-finite (condition 4.2(b), with the simple element taken of
the form `ξ_∞ ⊗ ξ_L` as Borel and Jacquet allow), annihilated by an ideal of finite
codimension in `Z(𝔤)` and slowly increasing. Below, `A_cusp` and `A_cusp(π)` denote the
spaces of Getz and Hahn with automorphic forms in this sense. Their proof of (9.40),
`A_cusp(π) = L²_cusp(π)_fin`, applies to this carrier: it uses the decomposition of
Corollary 9.1.3, the fact (Theorem 6.6.4) that the isomorphism types of a discrete
cuspidal representation and of its finite vectors determine each other, the convolution
identity of Lemma 9.7.2 and the cuspidality criterion of Lemma 9.2.3. The comparison of
Hom spaces below is made with (9.40) in this convention.

### The two multiplicities

The book does not write out a definition of these multiplicities; they are the numbers of
summands in a decomposition into irreducible summands. The statement expresses each
multiplicity as the dimension of a space of intertwiners, the usual intrinsic form:

- Hilbert side. A bounded intertwiner `V → S` has zero component in every irreducible
  summand of `S` inequivalent to `V` and, by Schur's lemma for irreducible unitary
  representations, a scalar multiple of a fixed unitary equivalence `V → P_i` as its
  component in each `P_i`. So `dim HomL2 = m`.
- Algebraic side. By (9.40), `A_cusp(π) = L²_cusp(π)_fin`, and the finite vectors of the
  finite orthogonal sum `P_1 ⊕ … ⊕ P_m` form the algebraic direct sum
  `(P_1)_fin ⊕ … ⊕ (P_m)_fin`, because the orthogonal projections onto the `P_i` commute
  with the group action. Each `(P_i)_fin` is an irreducible admissible module equivalent
  to `V_fin` (Theorems 6.6.2 and 6.6.4, printed pp. 170–172, PDF pp. 184–186), and
  Schur's lemma for irreducible admissible modules gives
  `dim Hom(V_fin, A_cusp(π)) = m`. The irreducible submodules equivalent to `V_fin`
  include more than the `(P_i)_fin` when `m ≥ 2`, for instance the image of
  `v ↦ T_1 v + T_2 v` for equivalences `T_i : V_fin → (P_i)_fin`; the number `m` is the
  number of summands in the chosen direct sum decomposition.

The algebraic side of the statement has the smooth finite vectors of `S` as target in
place of `A_cusp(π)`. The image of a nonzero module map from the irreducible module
`V_fin` is a submodule isomorphic to `V_fin`, so the centre `Z(𝔤)` of the enveloping
algebra acts on it through the infinitesimal character of `V_fin`, whose kernel `J` has
finite codimension. Each vector of the image is smooth, has its `K_∞`-types in a finite
set `Ξ`, is fixed by a compact open subgroup of `G(𝔸_f)` and is annihilated by `J`. In
the proof of Theorem 9.7.3, printed p. 267 (PDF p. 279), Getz and Hahn show that such
vectors of `L²_cusp([G])` are cuspidal automorphic forms: they are of moderate growth by
Lemma 4.4.13 and cuspidal in the sense of Definition 6.5.1. So, with automorphic forms in
the convention above, the image lies in `A_cusp(π)`, and the module maps from `V_fin`
into the smooth finite vectors of `S` are the module maps into `A_cusp(π)`.

The restriction isomorphism of the third clause is how the equality follows from the
proof in the book. A bounded intertwiner preserves `K_∞`-finite vectors, vectors fixed by
open subgroups of `G(𝔸_f)` and smooth vectors, and commutes with the derivatives
`lieDerivative I π X`, so it restricts to a module map on `V_fin`. Restriction is
injective because `V_fin` is dense in `V` (Lemma 9.7.2, printed p. 264, PDF p. 276). It is
surjective because a module map from `V_fin` lands in the finite vectors of finitely many
of the `P_i`, and on each `P_i` it is a scalar multiple of the restriction of a unitary
equivalence `V → P_i`, by Theorem 6.6.4 and Schur's lemma.

Registered sources: `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`;
`borel-jacquet-1979-automorphic`, SHA-256
`3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
