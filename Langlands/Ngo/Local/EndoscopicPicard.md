# Endoscopic transfer of the local Picard group

`EndoscopicPicardStatement` is the split geometric form of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, (3.11.1) and Lemma
3.11.2, p. 54. It concerns root data \(H\subseteq G\) on common
lattices over an algebraically closed field of good characteristic
for both based root data. The ambient Weyl group is finite. Choose
one root in each complementary pair as in `IsComplementaryHalf`.
Take an arc \(a_H\) on the endoscopic base whose composite \(a\)
with the map of invariant bases is generically regular semisimple.

The input groups are smooth commutative affine groups on the invariant
bases with their point functors identified with the cameral root
functors. Denote their restrictions by \(J_a,J_{H,a_H}\). These are
smooth and affine, and the morphism `endoscopicTransfer` between them
is an isomorphism on the punctured disc. For the induced map of local
Picard functors the statement gives

\[
1 \longrightarrow R \longrightarrow P(J_a)
  \longrightarrow P(J_{H,a_H}) \longrightarrow 1 .
\]

Here `HasPicardSequence` includes representability of the kernel by
an affine commutative group of finite type, faithfully flat local
surjectivity, and surjectivity on geometric points. Over any
algebraically closed extension \(L\) the boundary identifies \(R(L)\)
with \(J_{H,a_H}(L[[t]])/J_a(L[[t]])\) via the disc morphism.
The dimension of \(R\) is `resultantOrder`, the order along \(a_H\)
of the complementary half-product from §1.10.3. The statement also
identifies the length of the cokernel of the integral Lie map with
this same order, for use after changing the coefficient field.
