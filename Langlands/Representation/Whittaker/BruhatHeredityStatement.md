# Whittaker heredity from a finite Bruhat decomposition

This statement isolates the representation theory in the heredity step of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix D.2, p. 182.
The model is Rodier, *Modèles de Whittaker des représentations admissibles
des groupes réductifs p-adiques quasi-déployés*, author manuscript, V.2,
Theorem 4 and Lemma 6, and Casselman–Shalika, *The unramified principal
series of p-adic groups II. The Whittaker function*, Theorem 1.4, Lemma 1.5,
Theorem 1.6 and Corollary 1.7, pp. 210–213. The formulation below makes
the orbit properties used in that argument explicit. It does not assert
that a given algebraic group satisfies them.

## Geometry and character conventions

Let \(G\) be a Hausdorff locally compact group with a basis of open subgroups
at the identity. Let \(P,U\) be closed subgroups. Assume \(G=PC\) for some
compact subset \(C\) and that every compact subset of \(U\) lies in a compact
subgroup of \(U\). Take a homomorphism \(q:P\to M\) to a group, a smooth
normalizing character \(\delta\) of \(P\), a character \(\chi\) of \(U\)
with open kernel, and a character \(\chi_M\) on a subgroup \(U_M\) of \(M\).
Characters take values in \(\mathbb C^\times\).

`HasBruhatCells P U w` gives a finite disjoint covering of \(G\) by
\(Pr_iU\) in an order for which \(r_0=w\) and each initial union is open.
Each map \((p,u)\mapsto pr_i u\) must be open onto its image with the
subspace topology. `HeredityGeometry` asks for such a \(w\) and the
following stabilizer conditions.

* Whenever \(pw=wu\), we have \(\delta(p)=1\), \(q(p)\in U_M\) and
  \(\chi_M(q(p))=\chi(u)\). Every element of \(U_M\) occurs as such a \(q(p)\).
* For every \(x\notin PwU\), some \(px=xu\) has \(\delta(p)=1\),
  \(q(p)=1\) and \(\chi(u)\ne 1\).

The last condition expresses the obstruction on a smaller Bruhat cell.
The element acts trivially on the inducing fiber, whereas the Whittaker
character detects it. The first condition specifies the character transported
through the open cell, including the direction of conjugation.

## Statement

Let \(\pi\) be a complex representation of \(M\) whose inflation along
\(q\) is smooth. The normalized smooth induction consists of smooth vectors
for the action by right translation on functions with
\(f(px)=\delta(p)\pi(q(p))f(x)\). In the parabolic application \(q\) is
Levi projection and \(\delta=\delta_P^{1/2}\).

`BruhatHeredityStatement` asserts that there is a complex linear equivalence
\[
 \operatorname{Hom}_{U_M}(\pi,\chi_M)
 \ \simeq\
 \operatorname{Hom}_{U}
   \bigl(\operatorname{Ind}_{P}^{G}(\delta\cdot(\pi\circ q)),\chi\bigr).
\]
Here `Whittaker.functionals` uses the convention
\(\ell(\pi(u)v)=\chi(u)\ell(v)\) for a representation and character
on the same group. This is the dual form of the character quotient
comparison in Casselman–Shalika, Corollary 1.7. The equivalence is asserted
to exist without a choice of its scalar. In particular it transfers both
vanishing and the dimension-one property from the Levi. It gives no
normalization of an intertwining operator.
