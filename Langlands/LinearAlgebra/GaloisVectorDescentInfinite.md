# Matrix Hilbert 90 for locally constant cocycles of a Galois group

This internal linear algebra module extends Hilbert's Theorem 90 for `GL_n`
from finite automorphism groups (`GaloisVectorDescent.exists_matrix_coboundary`)
to the Galois group of a possibly infinite Galois extension with its Krull
topology, for cocycles that are locally constant. In Serre's terms this is
$H^1(\mathrm{Gal}(K/k),\mathrm{GL}_n(K))=1$ (*Galois Cohomology*, Chapter III,
§1.1, Lemma 1, p. 122), obtained from the finite case (*Local Fields*,
Chapter X, §1, Proposition 3, p. 151) by the description of the nonabelian
$H^1$ of a profinite group as the direct limit of the $H^1(G/U, A^U)$ over open
normal subgroups $U$ (*Galois Cohomology*, Chapter I, §5.1, p. 45): a locally
constant cocycle is inflated from the Galois group of a finite Galois
subextension.

## Statement

The setting is fields `k` and `K` in one universe with `K/k` Galois (Mathlib's
`IsGalois`, with no finiteness assumption) and a finite index type `n` with
decidable equality in any universe. The group `Gal(K/k)` carries Mathlib's Krull
topology.

`exists_matrix_coboundary_of_isLocallyConstant`: let `c : Gal(K/k) → Matrix n n K`
be locally constant, with `c 1 = 1` and
\[
 c(\sigma\tau)=c(\sigma)\,\sigma(c(\tau)),
\]
where `σ(-)` applies `σ` to every entry. Then there is `P : GL n K` with
`c σ * σ(P) = P` for every `σ`.

As in `exists_matrix_coboundary`, the values of `c` are not assumed invertible,
and the normalization `c 1 = 1` is a hypothesis: it is not implied by the
cocycle law for arbitrary matrices.

## Proof

1. The fibre `{σ | c σ = 1}` is open, because `c` is locally constant, and it
   contains `1`. By `InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois`
   it contains the fixing subgroup `N` of a finite Galois intermediate field
   `E`. By `InfiniteGalois.normal_iff_isGalois`, `N` is normal.
2. For `τ ∈ N` the cocycle law gives `c(στ) = c(σ)` and `c(τσ) = τ(c(σ))`.
   Writing `τσ = σ(σ⁻¹τσ)` with `σ⁻¹τσ ∈ N` shows `τ(c(σ)) = c(σ)`. So every
   entry of `c(σ)` lies in the fixed field of `N`, which is `E` by
   `InfiniteGalois.fixedField_fixingSubgroup`.
3. Restriction `r = AlgEquiv.restrictNormalHom E` from `Gal(K/k)` to the
   finite group `Gal(E/k)` is surjective (`AlgEquiv.restrictNormalHom_surjective`)
   with kernel `N` (`IntermediateField.restrictNormalHom_ker`). By step 2,
   `c` is constant on the fibres of `r`. Choosing a section `s` of `r`, the
   matrices `d(ρ) = c(s ρ)` with entries in `E` therefore satisfy
   `d(r σ) = c(σ)` after the inclusion `E → K` for every `σ`.
4. Because `r(σ)(x) = σ(x)` for `x ∈ E` (`AlgEquiv.restrictNormal_commutes`)
   and the inclusion `E → K` is injective, `d(1) = 1` and the cocycle law for
   `d` on `Gal(E/k)` follow from those of `c`.
5. `exists_matrix_coboundary`, applied to the whole finite group `Gal(E/k)` as
   a subgroup of itself, gives `P₀ : GL n E` with `d(ρ) ρ(P₀) = P₀`. Its image
   `P` in `GL n K` satisfies `c(σ) σ(P) = P`, by step 4 with `ρ = r(σ)`.

## Scope

The module concerns matrices only. The determinant-one normalization and the
translation to scheme points are carried out where they are needed, for
instance in `Stabilization.Geometric.Descent.SL2Pair.Hilbert90Proof`.
