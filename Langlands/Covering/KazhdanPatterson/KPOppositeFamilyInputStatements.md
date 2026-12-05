# Inputs comparing induction from a parabolic and from its opposite

This file states three propositions and proves none of them. They compare
the two normalized parabolic inductions of a genuine representation of a
covered Levi subgroup of a cover of \(\mathrm{GL}_r(F)\): the induction
along the standard parabolic of a block shape and the induction along the
opposite parabolic. Together they give the following consequence, which is
how Kaplan, Lapid and Zou use Proposition 5.2(5) for irreducible products:
if \(\tau\) is irreducible and admissible and \(i(\tau)\) is irreducible,
then \(\bar i(\tau)\cong i(\tau)\) (see "How the statements combine" below).
This file does not state that consequence.

## Setting

All three statements are for the same covers. \(F\) is a nonarchimedean
local field with residue field of order \(q\), \(n\) is invertible in
\(F\), \(\sigma\) is any central \(2\)-cocycle of \(\mathrm{GL}_r(F)\) with
values in the \(n\)-th roots of unity, \(D\) is an open local splitting of
the cover \(\tilde G\) whose topology is put on \(\tilde G\), and
\(\varepsilon\) is a faithful character of the coefficients. Let \(B\) be a
block shape of \(r\) with \(k\) blocks, with standard parabolic
\(\tilde P=\tilde M\tilde U\) and opposite parabolic
\(\tilde P^-=\tilde M\tilde U^-\) (`kpParabolicTriple`,
`kpOppositeParabolicTriple`). For a genuine smooth representation \(\tau\)
of the covered Levi \(\tilde M\) write
\[
i(\tau)=\texttt{kpNormalizedInduction}(\tau),\qquad
\bar i(\tau)=\texttt{kpOppositeNormalizedInduction}(\tau)
\]
for the normalized inductions from \(\tilde P\) and from \(\tilde P^-\).

**The unramified family.** For integers \(a_1,\dots,a_k\) (a function
`a : Fin B.length → ℤ`) and \(s\in\mathbb R\) let
\[
\tau_s=\tau\otimes\chi_s,\qquad
\chi_s(x)=\prod_{i=1}^k\lvert\det x_i\rvert^{s a_i},
\]
where \(x_1,\dots,x_k\) are the diagonal blocks of the image of
\(x\in\tilde M\) in \(\mathrm{GL}_r(F)\). In Lean,
\(\tau_s\) is
`(coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * a i)).obj τ`.
Since the \(a_i\) are integers,
\(\chi_s(x)=t^{\sum_i a_i\,\mathrm{val}(\det x_i)}\) with \(t=q^{-s}\), and
\(\chi_s\) is trivial on the intersection of \(\tilde M\) with the preimage
\(\tilde K_0\) of \(\mathrm{GL}_r(\mathcal O)\). Write
\(X_s=\bar i(\tau_s)\) and \(Y_s=i(\tau_s)\).

For a compact open subgroup \(K\) of \(\tilde G\) and a smooth
representation \(V\), \(V^K\) is the space of \(K\)-fixed vectors
(`fixedVectors`), and for \(g\in\tilde G\) the operator
\(v\mapsto e_K(gv)\) on \(V^K\), where \(e_K\) is the normalized average
over \(K\), is `Jacquet.compressedAction`. These operators span the action
of the Hecke algebra of \(K\) on \(V^K\).

## The statements

**`KPOppositeGenericIntertwinerStatement`.** Let \(\tau\) be irreducible
and let \(a_1,\dots,a_k\) be pairwise distinct. Then the set of \(s\in\mathbb R\)
for which no intertwiner \(X_s\to Y_s\) is nonzero on some vector is finite.

**`KPOppositeHeckeSpecializationStatement`.** Let \(\tau\) be admissible,
let \(a_1,\dots,a_k\) be any integers and let \(K\) be a compact open
subgroup of \(\tilde G\). Suppose that for infinitely many \(s\) some
intertwiner \(X_s\to Y_s\) is nonzero on some \(K\)-fixed vector. Then for
every \(s\) there is a nonzero linear map \(T:X_s^K\to Y_s^K\) with
\[
T\circ e_K\,g=e_K\,g\circ T\qquad\text{on }X_s^K,\text{ for all }g\in\tilde G .
\]

**`KPOppositeFixedDimensionStatement`.** Let \(\tau\) be admissible. Every
neighbourhood of the identity of \(\tilde G\) contains a compact open
subgroup \(K\) such that \(\bar i(\tau)^K\) and \(i(\tau)^K\) are
finite-dimensional of the same dimension.

Admissibility is `SmoothRep.IsAdmissible`: every space of fixed vectors of
an open subgroup is finitely generated.

## Why the statements hold

The arguments below are the mathematical reasons; none of them is
formalized in this file.

*Generic intertwiners.* By Frobenius reciprocity for \(\tilde P\),
\(\mathrm{Hom}(\bar i(\tau_s),i(\tau_s))\cong
\mathrm{Hom}(r(\bar i(\tau_s)),\tau_s)\), where \(r\) is the normalized
Jacquet functor along \(\tilde U\). In the filtration of
\(r\circ\bar i\) given by the geometric lemma (Bernstein–Zelevinsky 1977,
2.12, which Kaplan and Szpruch verify for covers), the double coset of the
open cell \(\tilde P^-\tilde P\) gives \(\tau_s\) as a subrepresentation,
and the other terms are indexed by the nontrivial double cosets, each with
an intersection matrix \((m_{ij})\) whose row and column sums are the block
sizes \(r_i\). Let \(z\) be an element of \(\tilde M\) lifting
\(\mathrm{diag}(\varpi^{Na_1}I_{r_1},\dots,\varpi^{Na_k}I_{r_k})\), with
\(N\) a multiple of \(n\) for which the lift is central in the covered
Levi subgroups that occur. It acts on \(\tau_s\) by the scalar
\(\omega_\tau(z)t^e\) with \(e=N\sum_i r_ia_i^2\). The term of a nontrivial
double coset with matrix \((m_{ij})\) is the normalized induction of a Weyl
conjugate of a normalized Jacquet module of \(\tau_s\). That Jacquet module
has finite length (Kaplan–Szpruch, Theorem 3.6), and \(z\) acts on each of
its composition factors by a scalar \(c\,t^{e'}\) with
\(e'=N\sum_{i,j}m_{ij}a_ia_j\), where \(c\) ranges over finitely many
constants that do not depend on \(s\). Since \(z\) is central, a polynomial
in \(z\) that kills the inducing representation also kills its induction.
Let \(q(z)\) be the product of the factors \(z-\mu\), one for each
composition factor of each of these Jacquet modules, counted with
multiplicity, where \(\mu\) is the scalar by which \(z\) acts on it. Then
\(q(z)\) kills every term of the filtration other than the open-cell term,
so it kills the quotient of \(r(\bar i(\tau_s))\) by the open-cell term,
and \(q(z)\) maps \(r(\bar i(\tau_s))\) into that term. Since
\[
e-e'=\tfrac N2\sum_{i,j}m_{ij}(a_i-a_j)^2>0
\]
for every nontrivial double coset when the \(a_i\) are distinct, no
\(\mu\) equals \(\omega_\tau(z)t^e\) for \(s\) outside a finite set. For
those \(s\), \(q(z)\) acts on the open-cell term by a nonzero scalar. So it
is a nonzero map \(r(\bar i(\tau_s))\to\tau_s\), and reciprocity gives a
nonzero intertwiner \(X_s\to Y_s\).

*Specialization.* By the Iwasawa decomposition
\(\tilde G=\tilde P^{\pm}\tilde K_0\), restriction to \(\tilde K_0\)
identifies \(X_s\) and \(Y_s\) with spaces of functions on \(\tilde K_0\)
that do not depend on \(s\), because \(\chi_s\) is trivial on
\(\tilde M\cap\tilde K_0\). After conjugating \(K\) into \(\tilde K_0\), the
spaces \(X_s^K\) and \(Y_s^K\) become fixed finite-dimensional spaces, and
each operator \(e_K\,g\) acts on them by a matrix whose entries are Laurent
polynomials in \(t\). Commuting with these operators is a system of linear
equations for \(T\) with Laurent polynomial coefficients. If it has a
nonzero solution for infinitely many \(t\), it has a nonzero solution over
\(\mathbb C(t)\), since otherwise a maximal minor of finitely many of the
equations would be a nonzero Laurent polynomial. Clearing denominators and
dividing by a power of \(t-t_0\) gives a nonzero solution at every
\(t_0\neq0\).

*Fixed dimensions.* Take \(K\) normal in \(\tilde K_0\) with an Iwahori
factorization, for instance the image under the splitting of a deep enough
principal congruence subgroup. Then
\[
\dim i(\tau)^K=\frac{[\tilde K_0:K]}{[\tilde P\cap\tilde K_0:\tilde P\cap K]}
\dim\tau^{\tilde M\cap K},
\]
and the same formula holds for \(\bar i(\tau)\) with \(\tilde P^-\). The two
indices agree, because both equal
\([\tilde M\cap\tilde K_0:\tilde M\cap K]\) times the index of a principal
congruence subgroup in the integral points of a unipotent radical, and
\(U\) and \(U^-\) have the same dimension.

## How the statements combine

Let \(\tau\) be irreducible and admissible, take distinct integers
\(a_i\), and suppose \(i(\tau)\) is irreducible.

1. By the first statement, for all \(s\) outside a finite set some
   intertwiner \(X_s\to Y_s\) is nonzero on a vector. That vector is fixed
   by one of countably many compact open subgroups that form a basis of
   neighbourhoods of the identity, so one subgroup \(K\) works for
   uncountably many \(s\).
2. The second statement at \(s=0\) gives a nonzero map
   \(T:\bar i(\tau)^K\to i(\tau)^K\) commuting with the operators
   \(e_K\,g\).
3. Take \(b\in\bar i(\tau)^K\) with \(Tb\neq0\). Let
   \(\sum_g c_g\,gb=0\) be a formal relation in \(\bar i(\tau)\). For every
   \(h\), averaging its \(h\)-translate over \(K\) gives
   \(\sum_g c_g\,e_K(hg\,b)=0\). Applying \(T\) and the commutation of step 2
   gives \(e_K(h\,y)=0\) for \(y=\sum_g c_g\,g\,Tb\) and every \(h\). If
   \(y\) were nonzero it would generate the irreducible \(i(\tau)\), so some
   combination of its translates would equal \(Tb\), and averaging over
   \(K\) would give \(Tb=e_K(Tb)=0\). So \(y=0\), and
   \(\sum c_g\,gb\mapsto\sum c_g\,g\,Tb\) is a well-defined surjective
   intertwiner from the subrepresentation generated by \(b\) onto
   \(i(\tau)\).
4. By the third statement, for arbitrarily small \(K'\) the \(K'\)-fixed
   vectors of \(\bar i(\tau)\) and \(i(\tau)\) have the same finite
   dimension. So the subrepresentation generated by \(b\) contains all
   \(K'\)-fixed vectors and the map of step 3 is injective on them. Hence it
   is defined on all of \(\bar i(\tau)\) and is an isomorphism onto
   \(i(\tau)\).

## Relation to the source

Kaplan, Lapid and Zou, Proposition 5.2(5), says that for every genuine
representation \(\pi\) of finite length of a covered Levi subgroup whose
restriction to the centre \(Z(\tilde G)\) of the cover is locally
\(\omega\) for a fixed genuine character \(\omega\) (their category
\(\mathcal M^{\mathrm{fl}}_\omega\)), the inductions from a parabolic and from
its opposite have the same Jordan–Hölder multiset. Locally \(\omega\)
(their §2) means that for each vector \(v\) there is one integer \(m\) with
\((\pi(z)-\omega(z))^m v=0\) for every \(z\in Z(\tilde G)\); the centre need
not act by scalars. They prove it as in Bernstein, Deligne and Kazhdan,
Lemma 5.4(iii). That proof computes the Hom space between the two
inductions for a generic unramified twist by the geometric lemma and
central characters, and concludes by the Langlands classification, generic
irreducibility and the regularity of characters in the twist. The first
statement above is that generic Hom computation, in a one-parameter family
with an integral exponent vector. The second and third statements replace
the use of characters: the second specializes the generic nonzero map to
the untwisted representation on fixed vectors, and the third supplies the
dimension count that turns a subquotient into an isomorphism. This route
gives only the consequence for irreducible \(i(\tau)\). The comparison of
Jordan–Hölder multisets in general is not stated here.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Representation Theory 27 (2023),
  §2, the categories of locally-\(\chi\) representations (pp. 1044–1045),
  and §5.2 Proposition 5.2(3) and (5) with their proofs (pp. 1069–1070).
  [Journal article](https://doi.org/10.1090/ert/659)
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem
  for reductive \(p\)-adic groups*, J. Analyse Math. 47 (1986), 180–192,
  §5.4, Lemma 5.4(iii) and its proof (pp. 189–190).
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive \(p\)-adic groups I*, Ann. Sci. ENS (4) 10 (1977), 441–472,
  Geometrical Lemma 2.12 (p. 448).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive \(p\)-adic groups*, Comm. Algebra 51
  (2023), 4363–4371, §3, the parabolic functors and the geometric lemma
  for covers, and Theorem 3.6 (p. 4369), finite length of Jacquet modules.
