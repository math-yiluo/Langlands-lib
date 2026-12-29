# Automorphisms fixing a maximal torus are inner by a torus image

The module `Langlands.GroupScheme.Reductive.TorusFixingInnerBasePoint` proves that an
automorphism of a reductive group scheme fixing a maximal torus pointwise comes from a
single base point of a group acting through the torus.

## Main result

`Langlands.GroupScheme.exists_basePointIso_eq_of_comp_eq`. Let `S` be a scheme and `G` a
reductive group scheme over `S` (`IsReductive G`). Let `i : T → G` be a closed subgroup
(`IsClosedSubgroup i`) whose source `T` is a relative torus (`RelativeTorus.IsTorus`) and
which is a fibrewise maximal torus (`IsFibrewiseMaximalTorus i`). Let `D` be a group scheme
over `S` with a faithful automorphic action `a` on `G` (`a.IsFaithful`), and let
`π : T → D` be a homomorphism such that for every `S`-scheme `V`, every `t ∈ T(V)` and every
`g ∈ G(V)` the point `π(t)` acts by conjugation by `i(t)`:

  `a.act (π t) g = i(t) · g · i(t)⁻¹`.

If an automorphism `σ` of `G` satisfies `i ≫ σ = i`, then `σ = a.basePointIso x` for some
section `x ∈ D(S)`. Here `AutomorphicAction.basePointIso` is the automorphism of `G` by which
a base point acts.

In the application, `D` is the image of `T` in the adjoint quotient `G/Z_G`, acting by the
inner action. The result then says that an automorphism fixing `T` pointwise is conjugation
by a section of `T/Z_G`. This is the familiar description of the automorphisms of `(G, T)`
that are trivial on `T` (compare Conrad, *Reductive group schemes* (2014), Corollary 6.1.15
and its proof, pp.195–196).

## Proof

1. `σ` and the identity of `G` are isogenies that agree on `T`. The Library's
   `reductiveIsogenyTorusRigidity` (the proof of `ReductiveIsogenyTorusRigidityStatement`,
   see [IsogenyTorusRigidityProof](IsogenyTorusRigidityProof.md)) then gives an fppf cover
   `{U_k → S}` and points `t_k ∈ T(U_k)` such that `σ` acts on the points of `G` over `U_k`
   as conjugation by `i(t_k)`.
2. By the hypothesis on `π`, the point `π(t_k) ∈ D(U_k)` acts on `G` over `U_k` as `σ`.
   Over any `V` mapping to `U_k` and `U_l`, the pullbacks of `π(t_k)` and `π(t_l)` act on
   every point of `G` in the same way, as `σ`. Faithfulness of `a` makes them equal.
3. The members of an fppf cover form an effective epimorphic family
   (`TorusFixingInnerBasePoint.fppfCover_effectiveEpiFamily`). This holds because the fppf
   topology is subcanonical, which Mathlib provides. So the compatible local points glue to
   a section `x ∈ D(S)` (`TorusFixingInnerBasePoint.exists_basePoint_of_fppf_local_points`).
4. Two endomorphisms of `G` are equal once they agree on all points. For a point `g ∈ G(V)`,
   both `a.basePointIso x` and `σ` agree after pullback to each member of the pulled-back
   cover `{U_k ×_S V → V}`, by step 2. That cover is again effective epimorphic, so they
   agree on `g`.

## Auxiliary declarations

- `TorusFixingInnerBasePoint.fppfCover_effectiveEpiFamily`: the members of a cover in the
  precoverage of flat, locally finitely presented morphisms form an effective epimorphic
  family.
- `TorusFixingInnerBasePoint.exists_basePoint_of_fppf_local_points`: sections of an
  `S`-scheme over the members of such a cover that agree after every pair of maps from a
  common `S`-scheme glue to a section over `S`.
