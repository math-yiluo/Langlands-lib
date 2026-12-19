# Proof of the toral conjugation statement

This module proves `ToralConjugationStatement` from
`Langlands.Endoscopy.Weighted.ToralConjugation` as the theorem
`toralConjugation`. The statement isolates the group-scheme comparison behind
the geometric lift in Halleck–Dubé,
[§16.1, p. 149](https://arxiv.org/pdf/2611.26750v1#page=149). The argument below
is the descent argument implemented in Lean.

## Setting

Let $M$ be an affine group scheme locally of finite type over a field $F$, let
$K/F$ be a field extension, let $x$ be a rational Lie vector of $M$, and let
$g\in M(K)$. Let $j_0:T_0\to M$ be a map from a commutative group scheme, and
write $\operatorname{Int}(g)$ for the inner automorphism `innerIso` of $M_K$
given by the section `sectionOver K g`. The hypotheses are that $j_{0,K}$ is a
maximal torus of $M_K$ and represents the full centralizer of
$\operatorname{Ad}(g)x_K$.

## Two lemmas on the conjugate vector

- `affineBaseChangeEquiv_constantPoint_sectionOver`: the constant point of
  `sectionOver K g` on the coefficient test $\operatorname{Spec}K$ is sent back
  to $g$ by `Lie.affineBaseChangeEquiv`. The proof identifies that constant
  point with the coefficient section through `AffineWeil.sectionsCoeffEquiv_left`
  and unfolds `sectionOver`.
- `kernelBaseChangeEquiv_symm_adjoint_extend`: the vector
  $\operatorname{Ad}(g)x_K$, transported to the Lie kernel of $M_K$ by the
  inverse of `Lie.kernelBaseChangeEquiv`, equals the image of the extended
  vector `Lie.kernelFieldExtension M x` under the map of Lie kernels induced by
  $\operatorname{Int}(g)$ (`Lie.targetMap`). It combines
  `Lie.targetMapLinear_innerIso`, which computes the kernel map of an inner
  automorphism as the adjoint action of its constant point, with
  `Lie.kernelBaseChangeLinearEquiv_adjoint`, which compares adjoint actions
  across the base-change equivalence, and the previous lemma.

A private lemma `isCommMonObj_of_iso'` transports commutativity of a group
scheme along an isomorphism, by comparing the multiplication on points through
`isoPointsEquiv`.

## The main proof

1. **Untwisting the conjugator.** Composing the representation hypothesis with
   $\operatorname{Int}(g)^{-1}$ (`IsRepresentedBy.comp_iso`) shows that
   $\operatorname{Int}(g)^{-1}\circ j_{0,K}$ represents the pullback of the
   centralizer of $\operatorname{Ad}(g)x_K$ along $\operatorname{Int}(g)$. By the
   second lemma and `Lie.elementCentralizer_comap_iso`, this pullback is the
   centralizer of $x_K$.
2. **Base change of rational representatives.** If $i:H\to M$ represents the
   centralizer of $x$ over $F$, then $i_K$ represents the centralizer of $x_K$:
   the centralizer commutes with field base change
   (`Lie.elementCentralizer_fieldBaseChange`) and representability is preserved
   by base change (`IsRepresentedBy.baseChange`).
3. **Existence.** `Lie.elementCentralizer_isClosedRepresentable` gives a closed
   immersion $i:D\to M$ representing the centralizer of $x$. Since $i_K$ and
   $\operatorname{Int}(g)^{-1}\circ j_{0,K}$ both represent the centralizer of
   $x_K$, `isoOfIsRepresentedBy` gives an isomorphism
   $E:D_K\cong(T_0)_K$ with $\operatorname{Int}(g)^{-1}\circ j_{0,K}\circ E=i_K$.
   Then $D_K$ is commutative, so $D$ is commutative by fpqc descent along
   $\operatorname{Spec}K\to\operatorname{Spec}F$ (`isCommMonObj_of_baseChange`,
   with `fieldExtension_fpqc`). The torus $j_{0,K}$ composed with
   $\operatorname{Int}(g)^{-1}$ is maximal, hence so is $i_K$
   (`IsMaximalTorus.comp_iso`, `IsMaximalTorus.iso_comp_iff`), and maximality of
   the closed subgroup $i$ over $F$ follows by `IsMaximalTorus.of_baseChange`.
4. **The conjugating isomorphism.** For any commutative representative
   $j:T\to M$ of the centralizer of $x$, the isomorphism $E:T_K\cong(T_0)_K$ of
   step 3 (now built from $j$) satisfies
   $j_{0,K}\circ E=\operatorname{Int}(g)\circ j_K$, which is `ConjugatesTori`.
5. **Uniqueness.** Two isomorphisms $c,c'$ satisfying `ConjugatesTori` for the
   same $g$ have $j_{0,K}\circ c=j_{0,K}\circ c'$. Since $j_{0,K}$ represents a
   subgroup functor, its underlying morphism is a monomorphism and can be
   cancelled (`IsRepresentedBy.hom_ext`), so $c=c'$.

## Imports

Besides the statement module, the proof uses
`Langlands.GroupScheme.Lie.RegularTorusDescent` (for
`Lie.elementCentralizer_comap_iso`), `Langlands.GroupScheme.Lie.InnerAdjoint`,
`Langlands.GroupScheme.RepresentedSubgroup`,
`Langlands.GroupScheme.Torus.MaximalAmbient` and
`Langlands.GroupScheme.Torus.MaximalTransport`.
