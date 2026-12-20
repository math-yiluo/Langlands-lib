# Component-indexed spectral terms of a global pair

Module: `Langlands.Endoscopy.Tempered.ComponentSum`.

## Mathematical content

Let `(G, ψ)` be a global pair as in Arthur, *The endoscopic classification of
representations: orthogonal and symplectic groups* (2013), §4.5 and §5.2, or as in
Mok, *Endoscopic classification of representations of quasi-split unitary groups*
(arXiv:1206.0882v5), §5.7 and §6.2. Its global identities in the critical cases are
written in terms of

- the global component group `𝒮_ψ`, a finite abelian group;
- the subset `𝒮_ψ,ell` of components that contain elliptic elements, equivalently a
  regular Weyl element (Arthur, the paragraph after (5.2.4); Mok §6.2);
- the sign character `ε^G_ψ` of `𝒮_ψ`, with values `±1`;
- the distinguished element `s_ψ` of `𝒮_ψ`;
- for each component `x`, the linear form `f ↦ f_G(ψ, x)` on global test functions
  `f ∈ H̃(G)` (the operator side, built from the global intertwining operators) and
  the linear form `f ↦ f'_G(ψ, x)` (the endoscopic side, the stable linear form of
  the endoscopic datum attached to `(ψ, x)`).

The structure `ComponentTerms` packages exactly these data. It does not construct
the linear forms from automorphic data; it fixes notation shared by the global
identities.

For a set `T` of components, `ComponentTerms.signedSum T f` is

`∑_{x ∈ T} ε^G_ψ(x) (f'_G(ψ, s_ψ x) − f_G(ψ, x))`,

with the endoscopic term first and the operator term second, as in Arthur (5.2.8),
(5.2.13), (4.5.16) and Mok (6.2.2), (6.2.10). Taking `T = 𝒮_ψ,ell` gives the elliptic
sum; taking `T` to be all of `𝒮_ψ` gives the full sum of Arthur (4.5.16) and Mok
(5.7.23).

`ComponentTerms.Generic` is the pair of conditions `s_ψ = 1` and `ε^G_ψ = 1`, which
hold when `ψ` is generic (Arthur, proof of Lemma 5.4.3 and the beginning of §6.4).

## Lemmas

- `ComponentTerms.signedSum_of_generic`: under `Generic`, the signed sum equals
  `∑_{x ∈ T} (f'_G(ψ, x) − f_G(ψ, x))`, still endoscopic minus operator. This is the
  passage from (5.2.8) to the form (6.4.2) of Arthur and (7.4.5–6) of Mok.
- `ComponentTerms.sum_op_sub_endo`: the sum written in the opposite order,
  `∑_{x ∈ T} ε^G_ψ(x) (f_G(ψ, x) − f'_G(ψ, s_ψ x))`, as in Mok (5.7.14) and (5.7.23),
  is the negative of `signedSum`.
- `ComponentTerms.sum_sub_eq_signedSum`: if `e : X ≃ T` identifies an abstract finite
  index set `X` with the components in `T`, and `a i`, `b i` are the operator and
  endoscopic terms at `e i` of one test function, then under `Generic` the sum
  `∑_{i ∈ X} (b i − a i)` equals the signed sum over `T`. This transports a vanishing
  sum along an identification of local and global components such as the map
  `x ↦ ẋ` of Arthur (6.4.2).

The proofs are direct rewriting of finite sums.

## Sources

- J. Arthur, *The Endoscopic Classification of Representations. Orthogonal and
  Symplectic Groups*, AMS Colloquium Publications 61, 2013: §4.5 (4.5.13), (4.5.16);
  §5.2 (5.2.4), (5.2.8), (5.2.13); §6.4 (6.4.2).
- C. P. Mok, *Endoscopic classification of representations of quasi-split unitary
  groups*, arXiv:1206.0882v5: (5.7.14), (5.7.23), (6.2.2), (6.2.10), Proposition 7.4.1.
