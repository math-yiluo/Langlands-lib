# Realizing the permutation operators by actual normalized operators

`PermutationDescentStatement` is the permutation case of the descent of
normalized intertwining operators through induction in stages in the proof
of Lemma 6.2.1 of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3, p. 104). For a permutation
$u=\sigma\in\mathfrak S_t$ with $\psi_{\sigma(i)}\cong\psi_i$, the source takes
the maximal parabolic $P'$ with Levi
$M'\cong\mathrm{GL}_{k_1+\dots+k_t}(E)\times G_0$ and, by
Kaletha–Mínguez–Shin–White, *Endoscopic classification of representations:
inner forms of unitary groups* (arXiv:1409.3731), Lemma 2.7.2, lets the paired
operator $\langle\tilde u,\tilde\pi_M\rangle R_P(w_u,\tilde\pi_M,\psi_M)$ descend
to the normalized intertwining operator of $\mathrm{GL}_{k_1+\dots+k_t}(E)$.

The statement yields the data `Presentation.Permutations` (in
`MaximalReduction`) with the actual GL operators. It uses the staged views,
inner lines and first factor operators of the module `StageDescent`
(`StageView`, `StageView.InnerLine`, `StageView.InnerLine.FirstFactor`).

## The merged GL induction and the realization

`Presentation.Merged.model A hc` is the merged GL induction `A` as a
`Classification.ParabolicModel`: the block parabolic of its shape, assumed
closed, with the Levi projection and section and the inflated normalizing
character. Its normalized induction of the merged Levi representation has
the section space `Merged.space A`.

`PermutationRealization D A hc` gives, for each block-preserving permutation
$\sigma$, a representative `w σ` in Levi coordinates of this model and the
actual operator `op σ` (`ParabolicModel.Operator`: a normalized map and an
extension), and, for each class $c$:

- `inner c`: a staged view of `D.ind c` with first factor the merged inducing
  representation on the block parabolic and second factor the class $c$
  itself (no induction), so that the first factor induction is
  `Merged.space A`;
- `permute c σ`: an `InnerLine` for `D.op c (D.perm σ)`;
- `factor c σ`: a `FirstFactor` of `permute c σ` for `(op σ).selfMap`, whose
  first factor representative is `(w σ).rep` (`representative`).

The block parabolic has compact left quotient (`compact`).

`PermutationDescentStatement` asserts that such a realization yields
`Q : Presentation.Permutations` with `Q.gl = A` whose operator for $\sigma$ is
`(op σ).selfMap`, the extension composed with the normalized map.

## How the hypotheses give the conclusion

For each class $c$ and permutation $\sigma$,
`GenericIntertwining.NormalizedStepStatement` applied to `permute c σ` gives
$R_0=\mathrm{induce}(J_0)$, and `ProductLevi.FirstNormalizedStatement` gives
$J_0\circ(\text{product}\,0).\text{equiv}=(\text{product}'\,0).\text{equiv}\circ(J_{1,0}\otimes\mathrm{id})$.
Two applications of `ProductLevi.view_induce`, with `compatible`, `initial` and
`factor`, turn the view of `D.op c (D.perm σ) f` into `(op σ).selfMap ⊗ id`
applied to the view of `f`. Reading the second factor through `secondTop`
gives the views and the descent identity of `Presentation.Permutations`,
with `gl = A`; the views are injective.

## Source scope

KMSW prove Lemma 2.7.2 for unitary groups and their inner forms. AGIKMS
applies it to its quasi-split classical groups. The statement assumes only
the parabolic data; the group-specific input, including holomorphy of the
normalized operators at zero, enters through the hypotheses.

This file contains the statement only.
