# Galois compatibility in simultaneous cameral charts

`Langlands.Ngo.Nonstandard.cameralCharacters` proves
[`CameralCharactersStatement`](CameralCharacters.md). Let $J$ and $K$ be the
cameral tori at $c$ and $h(c)$ over $F$. We assume good residue characteristic
over $k$, compatible actions of $D$ on the two data, a paired isomorphism
$(g,h)$ of the twists and regularity of $c$. The construction combines the
pointed description of a cameral torus in [Ngô, *Le lemme fondamental pour
les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), (1.4.2)
and §§1.4.4–5, pp. 13–14, with the comparison in §§1.12.4–6, pp. 24–25.
Identifying these tori with stabilizers as in Lemma 1.4.3 is a separate step.

## A common frame and two lifts

[`pairedUnits`](PairedUnitsProof.md) makes both lattice indices units in $k$.
By [`toralDescent`](ToralDescentProof.md), the given Cartan isomorphism $g$
and base isomorphism $h$ satisfy
$$
  \operatorname{cover}_N\circ g=h\circ\operatorname{cover}_M.
$$
The pullback of $c$ to $F^{\mathrm{sep}}$ is regular by `ToralTwist.regular_comp`.
Apply [`pointedOrbit`](../PointedOrbitProof.md) there to obtain a frame $s$
of the common torsor and a lift $x$ of $c$. The square gives a
[corresponding lift](CameralLifts.md) $g(x)$ of $h(c)$. Apply
[`cameralLattice`](../CameralLatticeProof.md) first to $(s,x)$ and then to
$(s,g(x))$. The two charts give an element of `PairedCharts` by
`pairedChartsOfLift`.

## The two actions in arbitrary simultaneous charts

Take any simultaneous charts with character maps $i,j$ and first pointing
$(s,x)$. By [`pointedMonodromy`](../PointedMonodromyProof.md) this pointing
gives a homomorphism $\pi$ from $\operatorname{Gal}(F^{\mathrm{sep}}/F)$ to
$W_A\rtimes D$. The [Weyl comparison](WeylComparisonProof.md) gives an
isomorphism $e:W_A\to W_B$ intertwining the rational character actions.
The compatible outer actions allow [`weylMonodromy`](WeylMonodromyProof.md)
to extend it to $E(w,d)=(e(w),d)$ on semidirect products. Using the second
index unit and these two coordinate identities,
[`pairedPointedMonodromy`](PairedPointedMonodromyProof.md) identifies
$E\circ\pi$ as pointed monodromy for $(s,g(x))$.

Now `chartAt_monodromy` on each side expresses the actual Galois action in
the chart by the integral weight action of the corresponding label. The
coordinate identities at $\pi(\sigma)$ give precisely the matching needed by
[`monodromyTori`](MonodromyToriProof.md). Thus for every $\sigma$ we have
$$
  (i^{-1}\sigma i)_{\mathbf Q}\circ\psi^*
    = \psi^*\circ(j^{-1}\sigma j)_{\mathbf Q},
  \qquad \psi^*:X_{B,\mathbf Q}\longrightarrow X_{A,\mathbf Q}.
$$
Only the first pointing requires a monodromy existence argument. All
characteristic hypotheses in the construction are on $k$.
