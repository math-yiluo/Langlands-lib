# Weyl representatives in the neutral centralizer

The ordinary coordinates in `EllipticComponent` form the torus of the two
odd sign spaces. The Weyl comparison here is derived from the rank one
formulas and the reciprocal weights of those coordinates. Its purpose is
to compare the dual torus action to the signed permutations of the
symplectic blocks in the real elliptic setting of
[AGIKMS, Appendix E.1](https://arxiv.org/abs/2410.13504v3) and
[Kaletha–Mezo, §6.10](https://arxiv.org/abs/2605.06922v1).

## Reflection formula

For a positive character \(\alpha\) and its coroot \(w\), assume a map
\(\varphi\) satisfying `EllipticCoroot.RankOne`. Write \(U,L\) for the
upper and lower transvections and set
\[
 n(t)=U(t)L(-t^{-1})U(t),\qquad N=\varphi(n(1)).
\]
The ordinary torus action \(T(a)\) scales the upper parameter by
\(\alpha(a)\) and the lower one by \(\alpha(a)^{-1}\), by the eigenvector
calculation applied to each term of the unipotent polynomials. The
matrix identity \(n(t)=\operatorname{diag}(t,t^{-1})n(1)\) then gives
\(T(a)N=T(w(\alpha(a)))N T(a)\). Cancelling the cocharacter action,
`Lift.reflection` proves
\[
 N T(a)=T\big(a/w(\alpha(a))\big)N.
\]
The short roots invert one coordinate and the difference roots interchange
two coordinates of the same sign. The module proves closure of the
identity component under composition by right translation. Consequently,
given `RealEllipticCorootStatement`, any subset of coordinates can be
inverted and any two of equal sign transposed by elements of this
component.

The theorem `correction` applies the full inversion lift for an odd Weil
element and the identity for an even one. This single lift corrects the
torus conjugation action of `ellipticSection` on every ordinary tuple,
independently of the section exponents. This assertion concerns actions
on torus elements. It does not give a homomorphism of the Weil group
into the centralizer or a pinned action on a reductive group.

## Normalizer statement

`Normalizes g` means that for every tuple \(a\) there is a tuple \(b\)
with \(gT(a)=T(b)g\). A signed permutation \(v\) acts on tuples by
pullback, taking coordinate \(i\) from \(v_1(i)\) and inverting it if
\(v_2(i)\) is true. `Induces g v` means \(gT(v^*a)=T(a)g\) for all
\(a\). The module proves that this implies `Normalizes g` by writing the
inverse pullback explicitly.

`RealEllipticOddWeylStatement` asserts that each normalizing element of
the identity component induces a unique signed permutation preserving the
two sign blocks. Conversely, assuming `RealEllipticCorootStatement`, every
such permutation is induced by some element of the identity component.
The module states this classification without proving it.
