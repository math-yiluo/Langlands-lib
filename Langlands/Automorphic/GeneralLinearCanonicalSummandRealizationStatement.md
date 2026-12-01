# Irreducible summands of canonical `L²([GL_{r+1}])` realized by automorphic forms

The module `Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationStatement` defines the
relation `IsCanonicalL2SummandRealization` and states the proposition
`GeneralLinearCanonicalSummandRealizationStatement`. It contains no proof. Both live in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`.

## Definition

Let `F : Type` be a number field and `r : ℕ`. `IsCanonicalL2SummandRealization P Q j` takes

- a complex subspace `P` of canonical `L²([GL_{r+1}])`, that is of
  `Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` for the group scheme `G = GL_{r+1}`
  over `F`;
- an irreducible automorphic operator subquotient `Q : IrreducibleOperatorSubquotient F r`,
  an irreducible numerator/denominator quotient of a space of automorphic forms of `GL_{r+1}`
  under the whole automorphic operator algebra;
- a complex-linear map `j : Q.Space →ₗ[ℂ] L²([GL_{r+1}])`.

It holds when the following five conditions hold.

1. `Q.subquotient.lower = ⊥`: the denominator of `Q` is zero. Then every element of `Q.Space`
   is the class `Q.subquotient.projection f` of a single form `f` of the numerator realization
   `Q.subquotient.upper`, so `Q` is an actual space of automorphic forms.
2. `j` is injective.
3. For every form `f` of the numerator, `j (Q.subquotient.projection f)` is the `L²` class of
   the continuous function `Q.subquotient.upper.toContinuous f`, in the sense of
   `IsCanonicalGeneralLinearFormClass F r`. That relation compares classes through the Library's
   identification `RestrictionSplitCentre.canonicalL2Equiv` of `[GL_{r+1}]` with the positive
   quotient of the chosen split component.
4. The closure of the range of `j` is `P`.
5. At every finite place `p`, for `g ∈ GL_{r+1}(F_p)` and `x ∈ Q.Space`,
   `j (Q.subquotient.localRepresentation p g x) = canonicalL2LocalAction F r p g (j x)`. The left
   side is the action of `GL_{r+1}(F_p)` on `Q` through its inclusion into the finite adelic
   group (`OperatorSubquotient.localRepresentation`). The right side restricts the right
   regular representation `canonicalL2RightAction` to `GL_{r+1}(F_p)`.

The relation is the noncuspidal counterpart of the conclusion of
`GeneralLinearCanonicalCuspidalSummandRealizationStatement`. There the forms are those of an
actual cuspidal realization. Here they are those of an irreducible automorphic operator
subquotient with zero denominator. `IrreducibleOperatorSubquotient` is the type of automorphic
representations used by `Langlands.Global.IsFiniteInducedConstituent` and
`Langlands.Global.CuspidalSupportExistenceStatement`.

## Statement

`GeneralLinearCanonicalSummandRealizationStatement` has three hypotheses:

- a number field `F : Type` with compact additive adele quotient;
- a natural number `r`;
- an irreducible closed invariant subspace `P` of canonical `L²([GL_{r+1}])` for
  `canonicalL2RightAction` (`Langlands.Analysis.IsIrreducibleSubrepresentation`).

It concludes that there are `Q : IrreducibleOperatorSubquotient F r` and a complex-linear `j`
with `IsCanonicalL2SummandRealization P Q j`. No cuspidality is assumed.

## Mathematical source

Getz–Hahn, Theorem 6.6.4, states that the space of `K`-finite vectors of a discrete automorphic
representation is an automorphic representation of `A_G \ G(𝔸_F)`. A discrete automorphic
representation is an irreducible closed `G(𝔸_F)`-invariant subspace `V` of `L²([G])`, where
`[G] = A_G G(F) \ G(𝔸_F)`. By Theorem 6.6.2 the `(𝔤, K_∞) × G(𝔸_F^∞)`-module `V_fin` of
`K`-finite vectors is admissible and irreducible. The proof of Theorem 6.6.4 views the elements of
`V_fin` as functions on `[G]` and shows that they are automorphic forms.

The proposition is the specialization of this assertion to `G = GL_{r+1}` on the canonical
quotient, for automorphic forms in the convention of Borel–Jacquet. There (§4.1) a function on
`G(𝔸)` is smooth if it is continuous, `C^∞` in the archimedean variable and locally constant in
the finite variable. An automorphic form (§4.2) is a smooth function that is left
`G(F)`-invariant, satisfies `f * ξ = f` for a simple element `ξ` of the Hecke algebra, is
annihilated by an ideal of finite codimension of `Z(𝔤_∞)` and is slowly increasing. The simple
element may be taken of the form `ξ_∞ ⊗ e_L`, with `e_L` the idempotent of a compact open
subgroup `L` of `G(𝔸_f)` (§3.2), so that `f` is right invariant under the single subgroup `L`.
The forms of `Q` lie in `Langlands.Automorphic.AutomorphicForms F (r + 1)` (module
`Langlands.Automorphic.Forms`), which implements these conditions for the matrix group: one
common open finite level, smooth archimedean slices, `K_∞`-finiteness, one ideal of finite
codimension in the enveloping centre for all slices, and a polynomial growth bound on each
finite slice.

This carrier differs from the one of Getz–Hahn. Their (6.1), p. 158, defines the smooth
functions on `A_G \ G(𝔸_F)` as the algebraic tensor product
`C^∞(A_G \ G(F_∞)) ⊗ C^∞(G(𝔸_F^∞))`, so all archimedean slices of such a function lie in one
finite-dimensional space. Actual automorphic forms need not have this property: for the adelic
lift of the weight-12 cusp form `Δ`, the slices at the finite parts of `diag(m⁻¹, m)` are, after
removing the common weight factor, multiples of `Δ(m² z)`, which are linearly independent. The
section "Smoothness convention" of the Markdown of
`Langlands.Global.AdelicIrreducibleSubrepresentationFormReduction` compares the two carriers.

Two steps of the printed proof of Theorem 6.6.4 do not give these conditions as they stand. The
`Z(𝔤)`-finiteness is taken from the infinitesimal character of Corollary 4.6.3, which the
October 2026 errata of Getz–Hahn (p. 1, §4.6) restrict to connected `K`. The standard maximal
compact subgroup of `GL_{r+1}(F_∞)` has a factor `O(r + 1)` at every real place. The moderate
growth is taken from Lemma 4.4.13, which bounds continuous seminorms of smooth vectors, not
values of functions. The Library proves the needed representative statement for a general
connected reductive `G` as `Langlands.Global.irreducibleSubrepresentationFiniteVectorAutomorphy`
(statement `Langlands.Global.IrreducibleSubrepresentationFiniteVectorAutomorphyStatement`).
Every `K`-finite vector of an irreducible closed invariant subspace of `L²([G])` is the class of
a function satisfying `IsAutomorphicFunctionOn` that is left invariant under `A_G`. The pointwise
growth comes from convolution on the quotient with a compactly supported reproducing function
`f_∞ ⊗ e_L`. The centre-finiteness comes from the scalar action of the actual enveloping centre
on archimedean-smooth vectors of finite level (`Langlands.Global.adelicSmoothCenterActsByScalar`),
which holds for the full maximal compact subgroup. The Markdown of that proof gives its sources.

For `G = GL_{r+1}` these representatives, read in the matrix model of `GL_{r+1}(𝔸_F)`, are the
forms of `Q`, and the irreducibility of `Q` under the automorphic operators (finite right
translations, `K_∞` and the enveloping algebra) is the irreducibility of `V_fin` in
Theorem 6.6.2. The map `j` sends a form to its class. It is injective because two continuous
functions with the same class agree, the quotient Haar measure having full support. The
`K`-finite vectors are dense in `V` (`Langlands.Global.subset_closure_canonicalL2FiniteVectors`),
so the closure of the range of `j` is `V`. Right translation of a function by an element of
`GL_{r+1}(F_p)` descends to right translation of its class, which gives the local intertwining.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024.
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, (6.1), p. 158 (PDF
  p. 172); Theorem 6.6.2, pp. 170–171 (PDF pp. 184–185); Theorem 6.6.4 with its proof, p. 172
  (PDF p. 186).
- J. R. Getz and H. Hahn, *Errata for An Introduction to Automorphic Representations*, October
  2026. `getz-hahn-2024-errata-2026-10`, SHA-256
  `e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`, p. 1, §4.6.
- A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, in *Automorphic
  Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, part 1, 1979,
  pp. 189–202. `borel-jacquet-1979-automorphic`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`, §§3.2 and 4.1, p. 194
  (PDF p. 189), and §4.2, p. 195 (PDF p. 190).
