# Lifting restricted fundamental classes to idèles

Let $E/F$ be a finite Galois extension of number fields, $G=\operatorname{Gal}(E/F)$, $J_E$ the
idèles and $C_E$ the idèle classes of $E$, as representations of $G$
(`relativeIdeleRepresentation`, `relativeIdeleClassRepresentation`; abbreviated `J` and `C`),
with the quotient map `quot` (`ideleQuotientCoefficients`). Let
$u\in H^2(G,C_E)$ be the arithmetic fundamental class `arithmeticClasses F E`. The module
`Langlands.Stabilization.Elliptic.TorusShaLift` proves that the restriction of $u$ to a
decomposition group comes from a class with coefficients in the idèles.

## The general step

`exists_lift`: let $d\colon H\to G$ be an injective homomorphism and $z$ an idèle-valued
two-cochain on $H$ such that `TorusTransfer.CompatibleLift d z` holds: $z$ is a two-cocycle for
the action through $d$, and its image in the idèle classes differs from a normalized
representative $y$ of $u$, composed with $d$, by the coboundary of a cochain $a$. Then
$\operatorname{Res}_{d(H)}(u)$ is the image of a class of $H^2(d(H),J_E)$. The class is that of
`transported d hd z`, the cochain $z$ transported to the image $d(H)$ through the isomorphism
`MonoidHom.ofInjective`; `transported_mem` checks the cocycle identity. Mathlib's
`H2π_comp_map` computes both sides on representatives, and the cochain $a$, transported to
$d(H)$, exhibits their difference as a coboundary (`H2π_eq_iff`).

## Finite and real places

- `exists_lift_finite v q`: for a finite place $q$ of $E$ above a finite place $v$ of $F$, with
  $d$ the decomposition map `FundamentalClass.decompositionHom v q`. Local class field theory
  (`localRelativeClassFormation` and `InvariantFamily.fundamentalClasses_of_relativeImages`)
  supplies a fundamental class of $E_q/F_v$, represented by a cocycle
  (`CompletionUnitCocycle.cohomologyClass_surjective`), and `TorusTransfer.finite_compatible`
  shows that placing it at $q$ gives a compatible lift.
- `exists_lift_real hreal ι K w hw hc`: for a real place $w$ of $F$ whose place above in the
  intermediate field $K$ is complex, with $d$ the restriction map `realRestrictHom ι K w`,
  assuming `RealFundamentalClassStatement`. `TorusTransfer.real_compatible` provides the sign
  idèle as a compatible lift, and `TorusTransfer.real_restrict_injective` the injectivity.

## Mathematical origin

This is the compatibility of the global fundamental class with the local fundamental classes:
the image of the local class of $E_w/F_v$ in $H^2(G_w,C_E)$ is the restriction of the global
class (Tate, *Number theoretic background* (1979), §1.6, printed pp. 8–9; Artin–Tate,
*Class Field Theory*, Chapter VII, §3). In the Library this compatibility is the
`LocalCompatibility` property of `arithmeticClasses` at finite places and
`RealFundamentalClassStatement` at real places, as packaged by `TorusTransfer.CompatibleLift`;
this module rewrites it as a statement about the subgroup $d(H)$ of $G$.
