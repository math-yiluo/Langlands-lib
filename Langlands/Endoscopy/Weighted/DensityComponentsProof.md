# Finite stabilizer fibers for unipotent densities: the proof

`Langlands.Endoscopy.Weighted.Unramified.densityComponents` proves
[`DensityComponentsStatement`](DensityComponents.md), the conjunction of
`ComponentSumStatement` (proved by `componentSum`) and
`DensityCoverStatement` (proved by `densityCover`). The statement
concerns the change of quotient in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195, compared with
the invariant measure on a unipotent class in Arthur, *The local
behaviour of weighted orbital integrals*, §5, pp. 245–247. The proof
uses only the given data, integration in stages from
[`QuotientOrbitalInStages`](../../Analysis/Local/QuotientOrbitalInStages.md),
the Borel section of
[`OrbitSection`](../../Global/OrbitSection.md) and the density
calculation `densityPresentation` of
[`DensityPieceProof`](DensityPieceProof.md).

`componentSum` is proved for a parameter space in every universe `v`.
`DensityComponentsStatement` uses it in the universe `max t m`, which
contains the product $Y\times X\times U$ of the compact parameters, the
unipotent variable and the radical.

Throughout, $A\le H$ are closed subgroups of $M$, $q_A$ and $q_H$ are the
quotient maps to $A\backslash M$ and $H\backslash M$, `m` and `n` are the
orbit measures of $A$ and $H$, and `c : Components le m n`. For a class
$i\in(A\cap H)\backslash H$ write $h_i$ for its chosen representative
`i.out`, an element of $H$.

## Counting left cosets

`relativeLeftQuotientMap_eq_out` says that the relative quotient map at
$g$ sends $i$ to $q_A(h_ig)$. This is the definition of
`relativeLeftQuotientMap` applied to $i=(A\cap H)h_i$.

`componentSum` takes a measurable $f:X\to M$ with $(q_H\circ f)_*\rho=n.\nu$.

1. `exists_continuous_isNormalizingFunction` gives a continuous normalizing
   function $\rho_0$ for $A$ and its Haar measure. Let $\kappa$ be
   `quotientInStagesKernel` for $H$, the Haar measure of $H$ and $\rho_0$, a
   kernel from $H\backslash M$ to $A\backslash M$. The Haar measure of $H$
   is s-finite because $H$ is closed, hence locally compact and
   σ-compact.
2. `IsCompatible.quotientInStagesKernel_comp`, with the compatibilities of
   `m` and `n`, gives $\kappa\circ n.\nu=m.\nu$.
3. `IsCompatible.quotientInStagesKernel_mk`, with `c.count` and
   `c.transport.map_eq`, gives for every $g\in M$ that $\kappa(Hg)$ is the
   image of counting measure on $(A\cap H)\backslash H$ under
   `relativeLeftQuotientMap A H g`. The formula holds at every
   representative $g$, so the kernel can be evaluated at $f(x)$ itself.
4. Let $s$ be measurable. Then
   $m.\nu(s)=\int\kappa(q)(s)\,dn.\nu(q)=\int\kappa(Hf(x))(s)\,d\rho(x)$
   by `Measure.bind_apply` and `lintegral_map`. Counting measure is the sum
   of the Dirac masses, so
   $\kappa(Hf(x))(s)=\sum_i\mathbf 1_s(q_A(h_if(x)))$.
5. `lintegral_tsum` exchanges the sum and the integral. The $i$-th term is
   $\rho\{x : q_A(h_if(x))\in s\}$, the value at $s$ of the image of
   $\rho$ under $x\mapsto q_A(h_if(x))$. This map is measurable because $f$
   is. `Measure.sum_apply` identifies the sum of these values with the
   value of the sum of measures.

No normality of $A$ in $H$ and no disjointness of the images is used.

## Pulling back the density calculation

Four small lemmas are used. `leftQuotientMap_mul_of_eq` says that
$Ha=Hb$ implies $Hag=Hbg$. For a moving orbit $P$ for $H$ and $h\in H$,
`MovingOrbit.conj_mul_left`, `MovingOrbit.ω_mul_left` and
`MovingOrbit.v_mul_left` give, for every $g$, that the conjugate of
$p_b$ by $hg$ is its conjugate by $g$, that $\omega(hg)=\omega(g)$, and that
$v_b(hg)=v_b(g)$. They follow from the fields `hp`, `hω` and `hv` of $P$.
The first also uses that `B.conj` is a right action
(`TwistedSpace.conj_mul`).

*A measurable lift.* `DensityData.Presentation.exists_lift` takes a closed
$H$ and a presentation $T$ of a measure $\sigma$ with continuous $j$ and
$k$. It gives $r_0:X\to M$ with $Hr_0(x)=Hr(x)$ for every $x$ such that
$(y,x,n)\mapsto r_0(x)j(n)k(y)$ is measurable. If $Y$ is empty, the
product $Y\times X\times U$ is empty and $r_0=r$ works. Otherwise fix
$y_0\in Y$. The field `T.measure` contains the measurability of
$(y,x,n)\mapsto Hr(x)j(n)k(y)$. Compose it with $x\mapsto(y_0,x,1)$ and
then with the homeomorphism `rightTranslate H (k y₀)⁻¹` of $H\backslash M$.
This gives the measurability of $x\mapsto Hr(x)$. The quotient is
Hausdorff by `leftQuotient_t2Space`, and $M$ is second countable and
σ-compact. `Langlands.Global.WeilSiegel.exists_measurable_orbit_section`
applied to $q_H$ gives a measurable $c$ with $q_H(c(Hg))=Hg$. Put
$r_0(x)=c(Hr(x))$. The radical carries the Borel structure of the rational
points, so $n\mapsto j(n)$ is measurable by continuity of $j$, and $k$ is
measurable by continuity.

The statement's page takes $y$ from the nonvanishing of the quotient
measure. The proof instead treats an empty $Y$ separately.

*Translating the presentation.* `DensityData.Presentation.exists_translate`
takes a presentation $T$ for $P$ and $\sigma$, a function $r'$ with
$r'(x)\in Hr(x)$ for every $x$, and a measure $\tau$ on $A\backslash M$ that
is the image of $dy\otimes(\nu\otimes du)$ under
$(y,x,n)\mapsto Ar'(x)j(n)k(y)$. It gives a presentation $U$ of $\tau$ for
`P.restrict le` with the same $j$, $i$, $k$ and $c$ and with $r'$ in place
of $r$. It also shows that `U.Heights V w` follows from `T.Heights V w`.
`intertwine` and `trivial` do not involve $r$. In `conjugate`, write
$r'(x)=hr(x)$ with $h\in H$. The conjugate of $p_b$ by $hr(x)$ is its
conjugate by $r(x)$, and $\omega(hr(x)k(y))=\omega(r(x)k(y))$. For the
heights keep the same family $h(n)$. The vector formula and the weight
of $j(n)$ do not involve $r$. After reassociating, the two weight
identities involving $r$ follow from `MovingOrbit.v_mul_left`.

*The cover.* `densityCover` applies `exists_lift` with `n.closed`. Put
$\rho=dy\otimes(\nu\otimes du)$ and $f(y,x,n)=r_0(x)j(n)k(y)$. By
`leftQuotientMap_mul_of_eq`, $Hf(y,x,n)=Hr(x)j(n)k(y)$, so `T.measure`
gives $(q_H\circ f)_*\rho=n.\nu$. Then `componentSum` gives
$m.\nu=\sum_i\sigma_i$, where $\sigma_i$ is the image of $\rho$ under
$(y,x,n)\mapsto q_A(h_if(y,x,n))$.

Fix $i$ and put $r'(x)=h_ir_0(x)$. Since $Hr_0(x)=Hr(x)$, the element
$r(x)r_0(x)^{-1}$ lies in $H$. So
$r'(x)=\bigl(h_i(r(x)r_0(x)^{-1})^{-1}\bigr)r(x)$ with the first factor in
$H$; the identity is checked by `group`. After reassociating,
$(y,x,n)\mapsto Ar'(x)j(n)k(y)$ is the map defining $\sigma_i$. It is
measure preserving onto its image (`Measurable.measurePreserving`).
`exists_translate` gives a presentation $U_i$ of $\sigma_i$ for
`P.restrict le` together with its heights. `densityPresentation` then
gives `(P.restrict le).Piece S σ_i`, from the root set, the Levi space,
`Denominators` and `Bounds`. Finally `Finite.equivFin` enumerates the
finite quotient $(A\cap H)\backslash H$ by `Fin N` with
$N=$ `Nat.card`. `Measure.sum_fintype` and `Equiv.sum_comp` turn
$\sum_i\sigma_i$ into the finite sum over `Fin N` required by
`MovingOrbit.Cover`.

The argument uses the invariances of $P$ under the larger group $H$.
The pieces are pieces for the restricted orbit, whose data are those of
$P$.
