# Norms of unramified units tensored with a lattice

The module `Langlands.Stabilization.Elliptic.UnramifiedTensorNorm` proves that at an
unramified place, the invariants of the valuation units tensored with a free lattice are norms.

## A vanishing criterion

`tensor_vanishing_zero`: let $G$ be a finite group, $A$ and $U$ integral representations,
$i\colon U\to A$ and $r\colon A\to U$ with $r\circ i=1$, $a\in H^2(G,A)$ a Tate class
(`IsTateClass`) and suppose $H^2(G,U)=0$. Then for every representation $D$ with free
underlying module, $\widehat H^0(G,U\otimes D)=0$.

*Proof.* Work in degree $2+(-2)$. By Tate's theorem for free coefficients (`freeTensorCup`), cup
product with $a$ maps $\widehat H^{-2}(G,D)$ onto $\widehat H^0(G,A\otimes D)$. A class $x$ of
$\widehat H^0(G,U\otimes D)$ equals $(r\otimes1)_*(i\otimes 1)_*x$, and
$(i\otimes1)_*x=a\smile y$; by naturality of cup products (`tensorCup_naturality`),
$(r\otimes 1)_*(a\smile y)=r_*(a)\smile y$, which is zero because
$\widehat H^2(G,U)\cong H^2(G,U)=0$. The degree is then moved from $2+(-2)$ to $0$
(`tateDegreeIso`).

## The unramified case

`integral_norm v w he D y`: let $E/F$ be a Galois extension of number fields, $w$ a finite place
of $E$ above the finite place $v$ of $F$, with ramification index $1$ (`he`), $D$ a
representation of $\operatorname{Gal}(E_w/F_v)$ with free underlying module, and $y$ an invariant
of $U_w\otimes D$, where $U_w$ is the group of valuation units (`localUnitsRepresentation`).
Then $y$ is a norm. The local Tate class is the fundamental class of $E_w/F_v$ from local class
field theory (`finiteInvariantStatement`, `localTateClass`); a uniformizer of $F_v$
(`exists_fixed_uniformizer`) splits $U_w\to E_w^\times$
(`localUnitsInclusion_comp_unitsRetraction`), and $H^2(\operatorname{Gal}(E_w/F_v),U_w)=0$ for
unramified extensions (`isZero_H2_localUnits_of_ramificationIdx`). The criterion above then
gives $\widehat H^0=0$, i.e. every invariant is a norm (`zeroClass_eq_zero_iff`).

## Mathematical origin

The units of an unramified extension of local fields are cohomologically trivial; with a free
lattice as coefficients this gives the vanishing of $\widehat H^0(U_w\otimes D)$ that enters the
computation of the cohomology of tori over number fields reviewed in Kottwitz, *Stable trace
formula: cuspidal tempered terms* (1984), §3.4. The proof here derives the degree-zero
statement from the Library's vanishing of $H^2$ and Tate's theorem rather than from the
cohomological triviality of $U_w$.
