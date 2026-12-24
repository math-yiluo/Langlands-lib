# Stable orbital integrals on the elliptic endoscopic tori of SL₂ for general elliptic triples

Let $F$ be a number field and $E/F$ a quadratic extension, presented as $F(\sqrt d)$ by `p E : Presentation E`. In the setting of [the specialization for general elliptic triples](Specialization.md), a [transfer index](Transfer.md) `B : GaloisTransfer.SL2.TransferIndex I e M R` attaches to $E$ a general elliptic endoscopic triple of the section $R$. Its group $H$ comes with an isomorphism `(B.torus E).iso : (schemeTorus (p E).d).toGrp ≅ H` from the norm-one torus $T_d=\{a+b\sqrt d : a^2-db^2=1\}$. It also comes with a bijection `(B.torus E).classes` from the regular rational points $z\in T_d(F)$ (those with $b\neq0$) to the endoscopic stable classes of $H$. The module `Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TorusEvaluation` evaluates the stable orbital integral of a transferred test function at such a class, using [stable orbital integrals on a commutative group](../../TorusOrbital.md).

It repeats, for the transfer index of general elliptic triples, the computation that the module [`Langlands.Stabilization.Elliptic.SL2.TorusEvaluation`](../../SL2/TorusEvaluation.md) carries out for the transfer index `SL2.TransferIndex`. The two auxiliary facts used come from that module:

- `points_comm_of_iso`: the points of a group scheme isomorphic to a commutative group scheme commute.
- `extendSection_adeles_eq`: for an affine group scheme $H$ over $F$, two rational points with the same image in $H(\overline F)$ have the same image in $H(\mathbb A)$.

## The representative of a torus class

Fix `B : TransferIndex I e M R`, test functions `T : R.Tests`, a quadratic extension $E$ and a regular point $z$ of $T_d(F)$. Write $w$ for the stable class `((B.torus E).classes z).val` of $H$ and $y$ for the rational point `(rationalTorusEquiv (p E).d).symm z.val` of the scheme torus.

- `TransferIndex.torusPoint B E z`: the rational point $\kappa(y)$ of $H$, that is `rationalPoints.map (B.torus E).iso.hom y` with $\kappa$ = `(B.torus E).iso`.
- `TransferIndex.rep_element_eq` (for affine $H$): the representative `w.rep.element` and `torusPoint B E z` $=\kappa(y)$ have the same image in $H(\mathbb A)$. By `(B.torus E).point` the geometric class of $w$ is the class of $\kappa(y)$ over $\overline F$, and it is also the class of the representative. Since the points of $H$ commute (`points_comm_of_iso`), conjugate points are equal (`TorusOrbital.mk_eq_mk_iff`). Then `extendSection_adeles_eq` passes from $\overline F$ to $\mathbb A$.
- `TransferIndex.f_rep_eq`: the transferred function `(T (B.index (some E))).f` at the adelic image of the representative equals `torusValue (B.torusTests T) E z`, the value of the pulled-back function `B.torusTests T` on $T_d(\mathbb A)$ at $y$. This follows from `rep_element_eq` and the definitions of `torusValue` and `torusTests`. The point $\kappa(y)$ seen in $H(\mathbb A)$ is the image under $\kappa$ of $y$ seen in $T_d(\mathbb A)$.

## The stable orbital integral

`TransferIndex.stableOrbital_torus_eq`: with `u := T (B.index (some E))`,

```
u.measures.stableOrbital u.f ((B.torus E).classes z).val =
  B.mass T E * torusValue (B.torusTests T) E z /
    (Coefficient.tauOne (Elliptic.torusAction ((B.torus E).classes z).val.rep.a)
      (Elliptic.torusAction_open ((B.torus E).classes z).val.rep.a) : ℂ)
```

Here `B.mass T E` is the covolume `u.measures.dg.covolume` of the measure on $H(F)\backslash H(\mathbb A)^1$. The proof applies `TorusOrbital.stableOrbital_eq` with the commutativity hypothesis `points_comm_of_iso (B.torus E).iso`. It then rewrites the value at the representative by `f_rep_eq`. The remaining factor is the relative Tamagawa invariant $\tau_1$ of the torus of the representative of $w$. The module [`Langlands.Stabilization.Elliptic.SL2.TorusTau`](../../SL2/TorusTau.md) shows that it equals $2$ (`tauOne_eq_two`).

## Provenance

These are internal computations. In the conventions of `RegularOrbitalData` they say the following: on an anisotropic torus $H\cong T_d$, the stable orbital integral at the regular point $z$ is the value of the test function at $z$, times the volume of $H(F)\backslash H(\mathbb A)^1$, divided by $\tau_1$. The elliptic endoscopic groups of $\mathrm{SL}_2$ other than $\mathrm{SL}_2$ itself are such norm-one tori (Labesse and Langlands, *L-indistinguishability for SL(2)*). This computation gives their stable orbital integrals in the trace coordinates of the specialization.
