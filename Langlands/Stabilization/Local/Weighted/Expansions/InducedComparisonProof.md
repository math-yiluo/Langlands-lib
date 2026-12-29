# Proper Levi comparison for an induced stable distribution

`inducedComparison` proves `InducedComparisonStatement` at all nine universe
levels `u v w x y z a b h`. It formalizes the reduction in the first case
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), III.7.4(i), printed p. 402, where
$A_{M'_\epsilon}\ne A_{M'}$. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

In the notation of II.3.8, pp. 293–294, the desired identity is

$$
 \rho^{\tilde G,\mathcal E}_J(\mathbf M',\delta)
 = \rho^{\tilde G}_J(\operatorname{transfert}(\delta)).
$$

`InducedCase` supplies the inducing stable distribution $\tau$, the equality
$\delta=\tau^{M'}$, the strict inclusion
$\mathcal A_{\tilde M}\subsetneq\mathcal A_{\tilde R}$ and the two induction
diagrams. The construction of these data from the semisimple element on
p. 402 lies outside the theorem. The proof gives properness directly and
then proves the identity for each $J$ given `ProperComparison` and the
individual primed formulas `StableInduction J`.

## Properness

`InducedCase.proper` takes a member of `D.levis`. By the filter defining
this finite set, $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)\ne 0$.
Suppose $\mathcal A_{\tilde L}=\mathcal A_{\tilde G}$. After this substitution,
`dDescent_ne_zero_iff` makes the orthogonal projection

$$
 \mathcal A_{\tilde R}\cap\mathcal A_{\tilde G}^{\perp}
 \longrightarrow
 \mathcal A_{\tilde M}\cap\mathcal A_{\tilde G}^{\perp}
$$

bijective. The two spaces therefore have equal dimension. Adding
$\dim\mathcal A_{\tilde G}$ on each side and using the two orthogonal
decompositions gives $\dim\mathcal A_{\tilde R}=\dim\mathcal A_{\tilde M}$.
This contradicts `U.strict` by finite dimensionality.

## Normalization of the two sums

Fix compatible Haar measures as in II.3.10, pp. 296–299, in particular
p. 297. Induction on geometric distributions is the transpose `induceAt`
of the constant term on tests. The distribution factors of the tensors
are quotients by the corresponding induction kernels. The germ factors
use `rationalU`, with root numerators over a common positive denominator
$N$, residue-normalized absolute value and equality near one up to Haar-null
sets. This accommodates the rescaled roots of the variants on pp. 299–300.

Both induction formulas use `descentD D.aG D.aR D.aM l`, the Euclidean
measure factor for the addition map
$\mathcal A_{\tilde R}^{\tilde M}\oplus\mathcal A_{\tilde R}^{\tilde L}
\to\mathcal A_{\tilde R}^{\tilde G}$. The lemma of II.3.12, p. 300, prints
$\tilde M$ as the lower index of $d$. We use $\tilde R$ as in II.3.10,
pp. 297 and 299, and II.1.14(i), p. 234 and formula (5) on p. 237, whose
proof II.3.12 invokes. We take stable input as in II.3.8 and III.7.4(i).

## Comparison in the tensor product

`InducedCase.compare_rho` applies `includeGerm` to both sides. This includes
the upper class space into all germs and tensors the inclusion with the
identity on the upper distribution quotient. Flatness over $\mathbb C$
preserves injectivity, so equality there suffices.

1. Replace $\delta$ by the induction of $\tau$. `EndoscopicDiagram.regroup`
   transfers and regroups the assumed $e$-weighted formulas of II.3.11,
   p. 299, giving the II.3.12 sum. Its term for $\tilde L$ is
   $$
   d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)
   \sum_{J'\mapsto J}
   (\operatorname{res}_{\tilde L}\otimes\operatorname{ind}_{\tilde R}^{\tilde M})
   \rho^{\tilde L,\mathcal E}_{J'}(\mathbf R',\tau).
   $$
2. `EndoscopicDiagram.transfer_induce` identifies the transfer of $\delta$
   with the induction of $\gamma=\operatorname{transfert}(\tau)$. The lemma
   `same_induction` uses `U.same` to identify the transposes in the two
   diagrams. `OrbitRows.ordinary_induction` now gives the parallel sum of
   II.3.10 for $\gamma$, using $N>0$ and `U.restricts`. The ordinary part
   of `OrbitalWeights.ordinaryRow` uses exactly the basis and weights of
   `OrbitalWeights.rho`.
3. Each $J'$ in `D.above l J` belongs to the lower class set by the filter
   defining `above` and the root and rank equalities `U.C.roots`.
   Properness lets `ProperComparison` replace the lower endoscopic tensor
   by $\rho^{\tilde L}_{J'}(\gamma)$. The private lemma `transport` identifies
   the two ways of mapping this tensor into the upper space. On a pure
   tensor, lift the quotient factor to a geometric representative by
   `mkQ_surjective`. Both maps apply `U.R l` to the germ and take the class
   of the same induced representative by `same_induction`. Tensor induction
   extends the equality to all tensors. The inner sums and then the outer
   sums agree term by term.
