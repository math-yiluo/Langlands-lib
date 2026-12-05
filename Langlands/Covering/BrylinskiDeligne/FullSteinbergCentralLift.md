# Lifting root families through central extensions

The module `Langlands.Covering.BrylinskiDeligne.FullSteinbergCentralLift`
holds the parts of Steinberg's proof of his Theorem 10 (*Lectures on
Chevalley Groups*, Chapter 7) that only use the relations of a family of root
elements inside a group. It works for arbitrary Steinberg presentation data
`D : SteinbergPresentationData ι` over a field \(F\), so no root system
appears here. The root-system arguments are in
[FullSteinbergLifting](FullSteinbergLifting.md) and
[FullSteinbergDiagonal](FullSteinbergDiagonal.md). The whole proof is
assembled in
[PinnedFullSteinbergUniversalProof](PinnedFullSteinbergUniversalProof.md).

Throughout, `x : ι → F → G` is a family of root elements in a group \(G\).
The words `D.weylWord x α a` \(=w_\alpha(a)\) and `D.torusWord x α a`
\(=h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\) are built from `x` by the formulas of
the presentation data.

## Perfectness

`FullSteinbergGroup.isPerfect D a ha`: if some unit \(a\) has
\(a^2\ne1\), the full Steinberg group `FullSteinbergGroup F D` is perfect. It
is a quotient of the Steinberg group of the rank-one branch
(`FullSteinbergGroup.ofSteinberg_surjective`), and that group is perfect by
`SteinbergGroup.isPerfect_of_rankOne`.

## Rank-one formulas for a family

Assume that `x` satisfies (A) and (B′), that is
`(D.withRank .one).SatisfiesSteinbergRelations x`. The following formulas
come from the same formulas in the rank-one Steinberg group by evaluation
(`SteinbergGroup.evaluate`):

- `family_zero`, `family_neg`: \(x_\alpha(0)=1\) and
  \(x_\alpha(-t)=x_\alpha(t)^{-1}\).
- `conj_weylWord_of_rankOne`:
  \(w_\alpha(a)x_\alpha(t)w_\alpha(a)^{-1}=x_{-\alpha}(-a^{-2}t)\).
- `conj_weylWord_opposite_of_rankOne`:
  \(w_\alpha(a)x_{-\alpha}(t)w_\alpha(a)^{-1}=x_\alpha(-a^2t)\).
- `conj_torusWord_of_rankOne`:
  \(h_\alpha(a)x_\alpha(t)h_\alpha(a)^{-1}=x_\alpha(a^2t)\), and
  `commutator_torusWord_of_rankOne`:
  \([h_\alpha(a),x_\alpha(t)]=x_\alpha((a^2-1)t)\).
- `conj_weylWord_weylWord_of_rankOne` and
  `weylWord_mul_weylWord_of_rankOne`: products and conjugates of Weyl words of
  one root.
- With relation (C) as well (`D.SatisfiesTorusRelations x`):
  `torusWord_commute_of_torus` (torus words of one root commute) and
  `conj_weylWord_torusWord_of_rankOne`:
  \(w_\alpha(a)h_\alpha(b)w_\alpha(a)^{-1}=h_{-\alpha}(b)\).

## The commutator lifts

Let `q : H →* G` be a central extension, `s : G → H` a set-theoretic section
of `q`, and \(a\) a unit with \(a^2\ne1\).

- `centralRootLift x s a α t` is Steinberg's lift
  \(\tilde x_\alpha(t)=[s(h_\alpha(a)),\,s(x_\alpha((a^2-1)^{-1}t))]\)
  (step (3) of the proof).
- `map_centralRootLift`: \(q(\tilde x_\alpha(t))=x_\alpha(t)\), by
  `commutator_torusWord_of_rankOne`.
- `commutatorElement_eq_centralRootLift`: the commutator of any lifts of
  \(h_\alpha(a)\) and \(x_\alpha((a^2-1)^{-1}t)\) is \(\tilde x_\alpha(t)\),
  since commutators in a central extension depend only on the images
  (`IsCentralExtension.commutatorElement_eq_of_map_eq`; step (2)).
- `conj_centralRootLift`: if \(q(g)\) carries \(h_\alpha(a)\) to
  \(h_\beta(a)\) and every \(x_\alpha(u)\) to \(x_\beta(du)\), then
  \(g\tilde x_\alpha(t)g^{-1}=\tilde x_\beta(dt)\) (steps (4) and (4′)).
- `centralRootLift_add` (step (7)): if any two lifts of root elements of
  \(\alpha\) commute, then
  \(\tilde x_\alpha(t)\tilde x_\alpha(u)=\tilde x_\alpha(t+u)\). Write
  \(\tilde x_\alpha(t+u)\) as the commutator of \(s(h_\alpha(a))\) with the
  product of the lifts \(B_t,B_u\) of \(x_\alpha(ct)\) and \(x_\alpha(cu)\),
  where \(c=(a^2-1)^{-1}\), expand, and use that \(B_t\) commutes with
  \(\tilde x_\alpha(u)\).
- `satisfiesRankOne_centralRootLift` (step (9)): if the lifts are additive
  and `x` also satisfies (C), the lifts satisfy (A) and (B′). The Weyl word of
  the lifts lifts the Weyl word of `x`, so `conj_centralRootLift` applies with
  the rank-one formulas above.

## Step (6c): commuting lifts by square scaling

- `biadditive_eq_one_of_squares`: let \(f\) be biadditive from \(F\times F\)
  to a group with \(f(b^2t,b^2u)=f(t,u)\) for all units \(b\). If units
  \(r,s\) satisfy \(r^2+s^2=1\) and \(r^2s^2\ne1\), then \(f\) is trivial.
  With \(v=r^2\) and \(w=s^2\),
  \(f(t,vwz)=f(vt,v\cdot wz)f(wt,w\cdot vz)=f(t,wz)f(t,vz)=f(t,z)\). Hence
  \(f(t,(1-vw)z)=1\) for all \(z\).
- `commute_of_sq_scaling`: let \(X\) be an additive line in \(G\) and suppose
  each unit \(b\) gives an element \(T(b)\) of \(G\) with
  \(T(b)X(t)T(b)^{-1}=X(b^2t)\). If \(F\) is prime (every element is a
  natural number), or has parameters \(r,s\) as above, then any two lifts of
  elements of \(X\) commute. In the prime case, all elements of \(X\) are
  powers of \(X(1)\). Otherwise the commutator pairing of lifts is central,
  biadditive and invariant under squares, so the previous lemma applies.
  This is step (6c) of Steinberg's proof. The module states it for an
  abstract line, and [FullSteinbergDiagonal](FullSteinbergDiagonal.md)
  applies it to every root, not only in rank one.

## Field parameters

- `exists_unit_pow_ne_one`: if \(F\) is infinite or \(|F|>4\), then for each
  \(1\le d\le3\) some unit \(v\) has \(v^d\ne1\). The polynomial
  \(X(X^d-1)\) has degree at most \(4\), so it does not vanish everywhere.
- `exists_sq_parameters` (printed p. 51): if \(F\) is infinite, or finite with
  \(|F|>4\) and \(|F|\ne9\), then \(F\) is prime or has units \(r,s\) with
  \(r^2+s^2=1\) and \(r^2s^2\ne1\).
  - In characteristic \(2\), take \(r=a\), \(s=1-a\) with \(a\) avoiding the
    roots of a polynomial of degree \(6\). A non-prime field of
    characteristic \(2\) with more than four elements has at least eight.
  - Otherwise take Steinberg's parameters \(r=2a/(1+a^2)\),
    \(s=(1-a^2)/(1+a^2)\) with \(a\) avoiding the roots of a polynomial of
    degree \(13\). A non-prime finite field of odd characteristic other
    than \(\mathbb F_9\) has at least \(25\) elements.

## Relation to the source

Steinberg's (6c) chooses \(v\) with \(v\) and \(1-v\) squares and uses
\(f(t,u)=f(tv,uv)\) as in (6b). The Lean lemma uses the invariance under
squares directly, with \(v=r^2\) and \(1-v=s^2\). It needs only
\(r^2s^2\ne1\) and gets the same field condition. Steinberg's statement and
the field-size bounds are on printed pp. 50–51.

## Sources

- Robert Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups`; PDF page = printed page plus 13.
  Chapter 7, Theorem 10 and its proof, printed pp. 49–51 (PDF pp. 62–64).
