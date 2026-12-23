# Stable orbital integrals on the elliptic endoscopic tori of SL₂

Let $F$ be a number field and $E/F$ a quadratic extension, presented as $F(\sqrt d)$ by `p E : Presentation E`. In the setting of [the specialization of the regular stabilization formula](Specialization.md), a `TransferIndex` attaches to $E$ an elliptic endoscopic triple whose group $H$ comes with an isomorphism `(B.torus E).iso : (schemeTorus (p E).d).toGrp ≅ H` from the norm-one torus $T_d=\{a+b\sqrt d : a^2-db^2=1\}$, and a bijection `(B.torus E).classes` from the regular rational points $z\in T_d(F)$ (those with $b\neq0$) to the endoscopic stable classes of $H$. This module evaluates the stable orbital integral of a transferred test function at such a class, using [stable orbital integrals on a commutative group](../TorusOrbital.md).

## Auxiliary facts

- `points_comm_of_iso`: if $\kappa\colon S\xrightarrow{\sim}H$ is an isomorphism from a commutative group scheme $S$, then the points of $H$ with values in any test object commute. Every point $x$ of $H$ equals $(x\circ\kappa^{-1})\circ\kappa$, composition with the homomorphism $\kappa$ is multiplicative (`MonObj.mul_comp`), and the points of $S$ commute.
- `extendSection_adeles_eq`: for an affine group scheme $H$ over $F$, two rational points with the same image in $H(\overline F)$ have the same image in $H(\mathbb A)$. Both images in $H(\mathbb A\otimes_F\overline F)$ are obtained from the $\overline F$-points along $\overline F\to\mathbb A\otimes_F\overline F$ and from the adelic points along $\mathbb A\to\mathbb A\otimes_F\overline F$ (`RegularDatum.affineMap_extendSection`), and the second extension is injective on points (`CocharacterDatum.affineMap_injective`).

## The representative of a torus class

Fix `B : TransferIndex I e M R`, test functions `T : R.Tests`, a quadratic extension $E$ and a regular point $z$ of $T_d(F)$, and write $w$ for the stable class `((B.torus E).classes z).val` of $H$ and $y$ for the rational point `(rationalTorusEquiv (p E).d).symm z.val` of the scheme torus.

- `torusPoint B E z`: the rational point $\kappa(y)$ of $H$, that is `rationalPoints.map (B.torus E).iso.hom y` with $\kappa$ = `(B.torus E).iso`.
- `rep_element_eq` (for affine $H$): the representative `w.rep.element` and `torusPoint B E z` $=\kappa(y)$ have the same image in $H(\mathbb A)$. The geometric class of $w$ is the class of the representative over $\overline F$, and by `TorusTransfer.point` it is also the class of $\kappa(y)$ (`classVia`). Since the points of $H$ commute (`points_comm_of_iso`), conjugate points are equal (`TorusOrbital.mk_eq_mk_iff`), and `extendSection_adeles_eq` passes from $\overline F$ to $\mathbb A$.
- `f_rep_eq`: the transferred function `(T (B.index (some E))).f` at the adelic image of the representative equals `torusValue (B.torusTests T) E z`, the pulled-back function `B.torusTests T` on $T_d(\mathbb A)$ at $y$. This is `rep_element_eq` together with the definitions of `torusValue` and `torusTests`, since $\kappa(y)$ seen in $H(\mathbb A)$ is the image under $\kappa$ of $y$ seen in $T_d(\mathbb A)$.

## The stable orbital integral

`stableOrbital_torus_eq`: with `u := T (B.index (some E))`,

```
u.measures.stableOrbital u.f ((B.torus E).classes z).val =
  B.mass T E * torusValue (B.torusTests T) E z /
    (Coefficient.tauOne (Elliptic.torusAction ((B.torus E).classes z).val.rep.a)
      (Elliptic.torusAction_open ((B.torus E).classes z).val.rep.a) : ℂ)
```

Here `B.mass T E` is the covolume `u.measures.dg.covolume` of the measure on $H(F)\backslash H(\mathbb A)^1$. The proof applies `TorusOrbital.stableOrbital_eq`, whose commutativity hypothesis is `points_comm_of_iso (B.torus E).iso`, and rewrites the value at the representative by `f_rep_eq`. The remaining factor is the relative Tamagawa invariant $\tau_1$ of the torus of the representative of $w$.

## Provenance

These are internal computations. They express, in the conventions of `RegularOrbitalData`, that on an anisotropic torus $H\cong T_d$ the stable orbital integral of the regular point $z$ is the value of the test function at $z$ times the volume of $H(F)\backslash H(\mathbb A)^1$, divided by $\tau_1$. The elliptic endoscopic groups of $\mathrm{SL}_2$ other than $\mathrm{SL}_2$ itself are such norm-one tori (Labesse and Langlands, *L-indistinguishability for SL(2)*), and this computation gives their stable orbital integrals in the trace coordinates of the specialization.
