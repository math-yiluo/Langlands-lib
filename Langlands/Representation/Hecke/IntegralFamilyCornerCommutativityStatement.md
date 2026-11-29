# Commutativity of the Hecke corners of an integral family at almost all places (statement)

Module `Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityStatement` contains one
proposition definition and no proof:

- `Langlands.Hecke.IntegralFamilyCornerCommutativityStatement`.

Let `G` be a connected reductive group over a number field `F`, and let `U v ≤ G(F_v)` be
compact open subgroups at the finite places that form an integral family: every regular
function on `G` is integral on `U v` for almost all `v`, and every point of `G(𝔸_F)` has its
`v`-component in `U v` for almost all `v`. The statement says that the Hecke algebra
`C_c^∞(G(F_v) // U v)` is commutative for almost all `v`. This is the commutativity of the
unramified Hecke algebra, for the subgroups of an integral family.

## Setting and notation from the Library

- `F` is a number field and `G : GroupScheme (Spec (CommRingCat.of F))` is affine
  (`IsAffine G.X.left`) and locally of finite type, with `IsConnectedReductive G` (module
  `Langlands.GroupScheme.Reductive.Basic`). For a finite place `v`, `G(F_v)` is
  `PlaceGroupPoints F G (.inr v)` with the Library's topology of local points, and
  `G(𝔸_F) = AdelicGroupPoints F G`; `atPlace F G (.inr v) g = g_v` is the local component.
- `AdelicGroupPoints.IsUniformlyIntegral F G K` (module `Langlands.Global.AdelicGroupLocalPoints`)
  says that, for every regular function `a` on `G`, at almost every finite place `v` the values
  of `a` on the subgroup `K (.inr v)` are integral. `AdelicGroupPoints.extendFinite F G K`
  (module `Langlands.Global.AdelicIwasawaAssembly`) extends a family of subgroups at the finite
  places by `⊤` at the archimedean places.
- For a Haar measure `μ` and a compact open subgroup `U` of `G(F_v)`,
  `Hecke.HeckeAlgebra.Corner μ U hU` (module `Langlands.Representation.Hecke.Corner`) is the
  ring of bi-`U`-invariant Schwartz–Bruhat functions on `G(F_v)` with the convolution of `μ`.

## Statement

**Data.** A number field `F : Type uF`; `G` as above with `IsConnectedReductive G`; the total
disconnectedness of `G(F_v)` at every finite place `v` (instance binder); open subgroups
`U v` of `G(F_v)` at the finite places, compact (`hU v`); Haar measures `μp v` on `G(F_v)`.

**Hypotheses.**

- (i) `IsUniformlyIntegral F G (extendFinite F G (fun v => (U v).toSubgroup))`;
- (ii) for every `g ∈ G(𝔸_F)`, `g_v ∈ U v` for all but finitely many finite places `v`.

**Conclusion.** For all but finitely many finite places `v`, `f * g = g * f` for all
`f g : Corner (μp v) (U v) (hU v)`.

## Remarks on the formalization

- **The two hypotheses.** They are the hypotheses (i) and (ii) of the Library statement
  `Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`, whose Markdown
  discusses them. Hypothesis (i) alone does not suffice: for `G = GL_2` and `U v` the principal
  congruence subgroup of level `v`, (i) holds and the corner algebras are not commutative (an
  irreducible module of the corner of dimension `q_v + 1 > 1` occurs, Getz–Hahn,
  Proposition 5.3.4).
- **The measures.** Replacing `μp v` by `t · μp v` with `t > 0` multiplies the convolution
  product by `t`, so commutativity does not depend on the choice of the Haar measures. They are
  bound because the corner algebra is defined for a given measure.
- **Instance binder.** `TotallyDisconnectedSpace G(F_v)` is true at every finite place (the
  topology of `G(F_v)` is the topology of evaluation of regular functions, a subspace topology
  of a product of copies of `F_v`). It is bound to match the setting in which the corner algebras
  are used.

## Why the statement is true

1. **Integral points.** Fix generators `a_1, …, a_n` of the coordinate ring of `G` and let
   `G(𝒪_v)` be the set of points of `G(F_v)` at which all `a_i` are integral. Hypothesis (i)
   gives `U v ⊆ G(𝒪_v)` for almost all `v`. If `G(𝒪_v) ⊄ U v` for infinitely many `v`, choose
   `k_v ∈ G(𝒪_v) \ U v` at these places and `k_v = 1` elsewhere. Every regular function is a
   polynomial in the `a_i` with coefficients integral at almost all places, so this family glues
   to a point of `G(𝔸_F)` (the Library's `AdelicGroupPoints.glue`), contradicting (ii). So
   `U v = G(𝒪_v)` for almost all `v`.
2. **Hyperspecial subgroups.** After inverting finitely many primes, the `a_i` generate a Hopf
   algebra over a ring of `S`-integers, that is, a model of `G` whose integral points at `v` are
   `G(𝒪_v)`. For almost all `v`, `G(𝒪_v)` is hyperspecial (Getz–Hahn, Proposition 2.4.8; Tits,
   3.9.1), and then `G` is unramified at `v`.
3. **Commutativity.** For `v` with `U v = G(𝒪_v)` hyperspecial, `Corner (μp v) (U v)` is the
   unramified Hecke algebra `C_c^∞(G(F_v) // U v)`, which is commutative (Getz–Hahn,
   Theorem 5.5.2, through the Satake isomorphism).

## Use and provenance

This is derived content, formulated for the Library. The commutativity of the unramified Hecke
algebra is in the sources for a hyperspecial subgroup; the derived part is that the subgroups of
an integral family in the sense of hypotheses (i) and (ii) are hyperspecial at almost all places
(step 1 and step 2). It is the input for the one-dimensionality of the unramified fixed lines in
the factorization of an irreducible closed invariant subspace of `L²([G])` (Library statement
`Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement`).

Sources:

- J. R. Getz and H. Hahn, *An introduction to automorphic representations, with a view toward
  trace formulae*, GTM 300 (2024), registered `getz-hahn-2024-automorphic-representations`.
  - Proposition 2.4.8 (printed p. 61, PDF p. 78): for a model of a reductive group over a ring
    of `S`-integers, the integral points are hyperspecial at almost all places.
  - Proposition 5.3.4 (printed p. 140, PDF p. 155): a smooth representation is irreducible if
    and only if its spaces of fixed vectors are irreducible modules of the corner algebras.
  - Definition 5.5.1 (printed p. 146, PDF p. 161) and Theorem 5.5.2 (printed p. 147,
    PDF p. 162): the unramified Hecke algebra of a hyperspecial subgroup is commutative.
- J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, part 1 (1979),
  registered `tits-1979-reductive-groups-local-fields`.
  - 3.9.1 (printed p. 55, PDF p. 59): integral points are hyperspecial at almost all places.
