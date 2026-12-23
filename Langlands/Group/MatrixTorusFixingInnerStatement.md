# Automorphisms of a complex matrix group fixing a maximal torus are inner

The module `Langlands.Group.MatrixTorusFixingInnerStatement` states, without proof, the
proposition `Langlands.Group.MatrixTorusFixingInnerStatement`: a complex form of Conrad,
*Reductive group schemes* (2014), Corollary 1.5.3, p. 41 (source
`conrad-2014-reductive-group-schemes`), for a connected reductive group given as a
Zariski closed subgroup of `GL_n(ℂ)`.

## Statement

For every `n : ℕ` and subgroups `G S : Subgroup (GL (Fin n) ℂ)` assume:

1. `IsPolynomiallyDefined G` (from `Langlands.Group.AlgebraicMatrixPowers`): membership in `G`
   is the common vanishing of a set of polynomials in the entries and inverse entries, so `G`
   is a Zariski closed subgroup of `GL_n(ℂ)`;
2. `IsConnected (G : Set (GL (Fin n) ℂ))` in the topology of `GL_n(ℂ)` inherited from the
   matrix entries;
3. every normal subgroup `N` of `G` all of whose elements `y` have `y - 1` nilpotent is trivial;
4. `S ≤ G` and `S` is connected;
5. some `p : GL (Fin n) ℂ` conjugates every `s ∈ S` to a diagonal matrix `Matrix.diagonal d`;
6. `G ⊓ Subgroup.centralizer S = S`: the centralizer of `S` in `G` is `S`.

Then for every `g : GL (Fin n) ℂ` such that `g * y * g⁻¹ ∈ G ↔ y ∈ G` for all `y` (conjugation
by `g` maps `G` onto itself) and `g * s = s * g` for all `s ∈ S`, there is `t ∈ S` with
`g * y * g⁻¹ = t * y * t⁻¹` for every `y ∈ G`.

## Relation to the source

Conrad's Corollary 1.5.3 says that for a connected reductive group `G` over an algebraically
closed field `k` with maximal torus `T`, the map `Aut(G, T) → Aut(R(G, T))` is surjective with
kernel `T(k)/Z_G(k)`. An automorphism fixing `T` pointwise acts trivially on the root datum, so
it is conjugation by a point of `T(k)`. The hypotheses above place the group in that setting
over `k = ℂ`:

- by 1 and 2, `G` is a Zariski closed subgroup, and an algebraic group over `ℂ` that is
  connected in the analytic topology is connected in the Zariski topology;
- the unipotent radical of `G` is a normal subgroup consisting of unipotent matrices, so 3
  makes `G` reductive;
- a centralizer in `G` is Zariski closed, so by 6 the group `S` is Zariski closed; by 5 it is
  diagonalizable, and by 4 it is connected, so `S` is a torus; any torus of `G` containing `S`
  centralizes `S`, so by 6 the torus `S` is maximal;
- conjugation by `g` restricts to an algebraic automorphism of `G` fixing `S` pointwise.

The connectedness of `S` cannot be dropped from the hypotheses that make `S` a torus: a
diagonalizable subgroup equal to its own centralizer need not be contained in any torus.

## Use

Hypotheses 1–3 are those that the structure `Langlands.Stabilization.Elliptic.DualModel` records
for the dual group `L.dual` of a matrix L-group (the fields `algebraic`, giving
`IsPolynomiallyDefined` through `Langlands.Endoscopy.Data.isPolynomiallyDefined_dual`, the
connectedness field `connected` of `MatrixLGroup`, and `reductive`), and hypotheses 5 and 6 are part of
`Langlands.Stabilization.Elliptic.IsDualEmbedding` for the image of a dual torus embedding. The
statement does not assume that `G` is stable under conjugate transpose.
