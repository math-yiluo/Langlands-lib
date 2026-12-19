# Reductions for the positivity of the Iwasawa heights

The module `Langlands.Endoscopy.Weighted.CentralizerPositivityReduction` proves two
reductions used for Arthur's positivity lemma
([`CentralizerPositivityStatement`](CentralizerPositivity.md)): a reduction of positivity of the
negative heights to the chamber subgroups, valid for any
[`TwistedHeightData`](TwistedHeight.md), and the shape of the reflections realized by a
[`RootRealization`](CentralizerRealization.md).

## Reduction to the chamber subgroups

Let `D : TwistedHeightData B U M R a`, with chamber subgroups $N(S)$, Levi embedding
$m\mapsto m$ and height $H_S(g)$ for the chambers $S\in$ `parabolics R a`.

* `TwistedHeightData.height_of_mem`: $H_S(n)=0$ for $n\in N(S)$. This is `height_eq` with
  Levi factor $1$ and $k=1$, together with $H(1)=0$ from `leviHeight_mul`.
* `TwistedHeightData.exists_neg_height_sub`: for chambers $S$, $S'$ and $g$ there is
  $n'\in N(S')$ with $-H_S(g)+H_{S'}(g)=-H_S(n')$. This is the first step of the proof of
  Arthur's Lemma 3.6 (Invent. Math. 32 (1976), p. 221). The field `factor` writes
  $g=u'm'k$ with $u'\in N(S')$ and $k\in K$, and `height_eq` gives $H_{S'}(g)=H(m')$, the Levi
  height of $m'$. Put $n'=m'^{-1}u'm'$; it lies in $N(S')$ by the field `normalizes`, applied
  to $m'^{-1}$. Then $g=m'n'k$, and `height_mul` gives $H_S(g)=H(m')+H_S(n')$. The two
  Levi terms cancel.
* `TwistedHeightData.isPositiveOrthogonalSet_neg_height`: if for all chambers $S$, $S'$
  adjacent along $v$ (`IsAdjacentAlong R a S S' v`) and every $n\in N(S')$ the vector
  $-H_S(n)$ is a nonnegative multiple of $v$, then $\{-H_S(g)\}$ is a
  [positive orthogonal set](../../LinearAlgebra/GMFamilyOrthogonalSetLimitStatement.md) for
  every $g$. Indeed $(-H_S(g))-(-H_{S'}(g))=-H_S(n')$ with $n'\in N(S')$ by the previous
  item.

## Realized reflections

Let `Rr : RootRealization i R` realize the roots `R` in the cocharacter space of a split
torus $A_0$, with cocharacter vectors $\nu\mapsto$ `Rr.vector ν`.

* The additive map [`RootRealization.cocharacterVectorHom`](LeviTorusUnipotent.md) gives
  `vector_zero`, `vector_neg` and `vector_sub`. The addition and integer-scaling formulas
  `vector_add` and `vector_zsmul` are in [LeviFaceHeightProof](LeviFaceHeightProof.md).
  `vector_mem_space` says the vectors lie in the realized subspace `Rr.space`.
* `RootRealization.eq_zero_of_inner_vector`: a vector of `Rr.space` orthogonal to all
  cocharacter vectors is zero. Every element of $\mathbb R\otimes_{\mathbb Z}X_*(A_0)$ is a sum
  of tensors $r\otimes\nu=r\cdot(1\otimes\nu)$ (induction on the tensor product), so such a
  vector $x$ is orthogonal to the whole of `Rr.space`, in particular to itself.
* `RootRealization.exists_relativeRoot`: a root $\alpha\in R$ lying in `Rr.space` is
  represented by a relative root $\chi$ of $A_0$:
  $\langle\alpha,\mathrm{vector}(\nu)\rangle=\langle\chi,\nu\rangle$ for every cocharacter
  $\nu$. By the field `roots`, otherwise $\alpha$ would lie in the auxiliary set `pad`, whose
  span is the orthogonal complement of `Rr.space`; then $\alpha=0$, which `pad` does not
  contain (`IsRootSet`).
* `RootRealization.exists_reflection`: under `RealizesReflections`, for such a root $\alpha$
  there are a rational point $n$ of the normalizer of $A_0$ and a relative root $\chi$
  representing $\alpha$ such that the action of $n$ on cocharacter vectors is
  $$\mathrm{vector}(\nu\circ n)=\mathrm{vector}(\nu)-\langle\chi,\nu\rangle\,
  \frac{2}{\langle\alpha,\alpha\rangle}\,\alpha .$$
  This rewrites the reflection formula of `RealizesReflections` with
  $\langle\mathrm{vector}(\nu),\alpha\rangle=\langle\chi,\nu\rangle$. In particular $n$ fixes
  the vector of every cocharacter orthogonal to $\alpha$.
* `RootRealization.exists_coroot_eq_vector`: for such a root $\alpha\ne0$, the coroot vector
  $\frac{2}{\langle\alpha,\alpha\rangle}\alpha$ is a rational multiple of a cocharacter vector:
  $k\cdot\frac{2}{\langle\alpha,\alpha\rangle}\alpha=\mathrm{vector}(\nu-\nu\circ n)$ with
  $k=\langle\chi,\nu\rangle\ne0$. Such a $\nu$ exists by `eq_zero_of_inner_vector`, since
  $\alpha\ne0$ lies in `Rr.space`.
