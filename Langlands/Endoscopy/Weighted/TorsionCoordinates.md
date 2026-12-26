# An unramified torus position and adjoint coordinates for a torsion point

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 151–152, starts unramified descent by choosing an integral
representative of the torsion factor $\epsilon$ of a semisimple element,
and the 15 May 2006 manuscript *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales*, §5.3(iv), p. 60, moves $\epsilon$ into a reference
torus by an unramified conjugator. The modules
[`TorsionPosition`](TorsionPosition.md) and
[`TorsionAlignment`](TorsionAlignment.md) carry out the transport assuming
two pieces of data: a `TorsionPosition` of $\epsilon$ and
`AdjointCoordinates` for the connected centralizer. The proposition
`Langlands.Endoscopy.Weighted.Unramified.TorsionCoordinatesStatement` of
this module asserts that both exist under the geometric hypotheses of the
descent. This module states the proposition and does not prove it.

## The statement

Let $F$ be a nonarchimedean local field of characteristic zero with
separable closure $\bar F$ (an algebraic closure, since the characteristic
is zero), $p$ its residue characteristic, and $D$ a
[reference diagram](DiagramUnramifiedTori.md) with endoscopic group $H$,
reductive model of $H$ and reference maximal torus $U$ of $H$. Write
$H(\bar F)$ for `D.H.affinePoints A`, where `A` is $\bar F$ as an
$F$-algebra. The hypotheses are:

* `eps` is a point $\epsilon\in H(\bar F)$ with
  `DiagramTorsion (residueChar F) eps`: $\epsilon^n=1$ for some $n>0$
  prime to $p$;
* `α : Aut D.H` is an automorphism of $H$ over $F$ whose map on
  $\bar F$-points is conjugation by $\epsilon$, that is
  `D.H.affinePointsTarget α.asIso.hom A = (MulAut.conj eps).toMonoidHom`;
* `j : E ⟶ D.H` satisfies `IsConnectedFixed α j`: $E$ is the neutral
  component of the fixed subgroup of $\alpha$, the connected centralizer
  $Z_H(\epsilon)^\circ$, which is defined over $F$ because $\alpha$ is;
* `IsQuasiSplit E`, and `M : IntegralModel ↥𝒪[F] F E` is an integral model
  with `IsReductive M.group`, so that $E$ is unramified.

The conclusion is the existence of `P : TorsionPosition D eps` together
with an element of `P.AdjointCoordinates C`, where $C$ is the image
`(E.affinePointsTarget j A).range` of $E(\bar F)$ in $H(\bar F)$.
Unfolding the two structures, this asks for

* a torus $S$ over $F$ and a maximal torus $s:S\to H$ over $F$ with
  $\epsilon\in s(S(\bar F))$;
* an element $y\in H(\bar F)$ coming from $H(F^{\mathrm{nr}})$, where
  $F^{\mathrm{nr}}$ is `inertiaFixedField F`, with
  $y\,s(S(\bar F))\,y^{-1}=u(U(\bar F))$ for the reference torus
  $u:U\to H$;
* writing $T$ for the centralizer of $s(S(\bar F))$ in $H(\bar F)$ (the
  subgroup `P.axis`), a finite family of finite extensions $L_i/F$ inside
  $\bar F$ and Galois-equivariant homomorphisms
  $c_i:T\to\prod_{L_i\to\bar F}\bar F^\times$ (`RootOrbitUnits`), jointly
  surjective, such that an element of $T$ on which every $c_i$ is trivial
  centralizes $C$.

## Why the statement holds

The following argument explains the statement; it is not part of this
module. A maximally split maximal torus
$S$ of the quasi-split group $E$, chosen inside an integral torus of the
reductive model, splits over $F^{\mathrm{nr}}$. Since $\epsilon$ has finite
order it is semisimple; $S$ centralizes $\epsilon$, so $\epsilon$ lies in
the centralizer of $S$ in $H$, which is a maximal torus by Steinberg's
theorem on the fixed points of semisimple automorphisms (Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, Theorem 1.1.A). That centralizer
commutes with $\epsilon$, hence lies in $E$ and equals $S$; thus $S$ is
maximal in $H$ and contains $\epsilon$. The torus $U$ also splits over
$F^{\mathrm{nr}}$, and two split maximal tori of the base change of $H$ to
$F^{\mathrm{nr}}$ are conjugate by an $F^{\mathrm{nr}}$-point (Borel,
*Linear Algebraic Groups*, Theorem 20.9(ii)). Finally $T=S(\bar F)$, and the
simple roots of $E$ with respect to $S$ and an $F$-Borel subgroup
containing $S$ form a Galois-stable set; grouping them into Galois orbits,
with $L_i$ the field of definition of a representative, gives the
coordinates $c_i$. They are jointly surjective because the simple roots
are linearly independent and $\bar F^\times$ is divisible, and their
common kernel is the centre of $E(\bar F)$ intersected with $S(\bar F)$,
which centralizes $C$.
