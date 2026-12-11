# Haar scaling of an automorphism displacement through a vector filtration

Let `G` be a locally compact, Hausdorff, second countable topological group and `α` a
continuous automorphism of `G`. The displacement of `α` is `twistedConjugationMap α`,
`x ↦ (α x)⁻¹ x`. The Library theorem
`HaarModulus.VectorFiltration.map_twistedConjugationMap_of_vectorFiltration` computes the image
of a Haar measure under this map when `α` is conjugation by an element of the normalizer of a
filtration. This module removes the restriction to conjugations. Twisted orbital integrals
need it: there the displacement on the unipotent radical is that of a conjugation composed
with the cyclic automorphism of the group, as in the descent of twisted orbital integrals to
a Levi subgroup [Labesse, Astérisque 257 (1999), pp. 90–91].

## Statement

`map_twistedConjugationMap_of_automorphismFiltration` takes the following data and
hypotheses:

- a field `k` that is a nonarchimedean local field;
- subgroups `F 0 ≥ F 1 ≥ ⋯ ≥ F N = ⊥` of `G`, with `F 0` closed and every point of `F 0` in a
  compact open subgroup of `F 0`;
- an automorphism `α` with `α x ∈ F r ↔ x ∈ F r` for `r ≤ N`;
- coordinates `q r : F r → k^(n r)` for `r < N` that are additive, continuous, open and
  surjective, with kernel `F (r + 1)`;
- `k`-linear automorphisms `D r` of `k^(n r)` with `D r (q r x) = q r x - q r (α x)`.

Its conclusion: for every Haar measure `μ` on `F 0`, the image of `μ` under the displacement
of the restriction `subgroupAutomorphism (F 0) α` is
`displacementFiltrationFactor D 0 N • μ`, that is `μ` times
`∏_{r < N} (distribHaarChar k (det (D r)))⁻¹`.

## Proof

The proof is the one of the Library theorem, with `subgroupAutomorphism (F r) α` in place of
conjugation. It is a descending induction along the filtration. At `F N = ⊥` the displacement
is the identity. For the step from `F (r + 1)` to `F r`, `F (r + 1)` is a closed normal
subgroup of `F r`, being the kernel of the additive map `q r`. The inductive hypothesis is
moved to `F (r + 1)` viewed as a subgroup of `F r`; this is a private copy of the Library's
private `map_displacement_of_equiv`. Then the Library theorem
`QuotientIntegration.map_twistedConjugationMap_of_vectorQuotient` multiplies its factor by the
factor of `D r` on the vector quotient. Unimodularity of the groups involved comes from
`Langlands.Haar.compactOpenCoverUnimodularity`.
