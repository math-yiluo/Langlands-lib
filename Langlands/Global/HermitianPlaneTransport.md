# Transport of plane orbits by a unit and a translation

`IsPlaneLevelUnit O n t` means that both $t$ and $t^{-1}$ differ from one
by elements of $nO$. Right multiplication by $t$ preserves the integral
grid and the subset `planePivotRegion` where the middle coordinate is
one modulo $nO$. The latter is compact and open when both $O$ and $nO$
are compact and open. The congruence orbit at an integral parameter lies
in this region by the displacement condition on the subgroup.

`planeLevelTransport t φ a` first multiplies the vector on the right by $t$
and then adds $\varphi(y)a$ to the last coordinate, using the new middle
coordinate $y$. Under the topological hypotheses of
`IsPlaneLevelUnit.measurePreserving`, the right action preserves additive
Haar measure because it permutes the compact open grid. The shift with
continuous $\varphi$ preserves this measure by `measurePreserving_planeShift`.
For a reciprocal on the summand $e$ and integral $a$ the transport preserves
the region. If $ea=a$, the new self-pairing there is
$\sigma(t)Q(v,v)t+a+\sigma(a)$ by `IsPlaneReciprocal.transport_value`.

These formulas combine the scale isometry and the shift of
`HermitianPlaneShift`. Write $b'=\sigma(t)bt$. Right multiplication
commutes with each plane isometry when the diagonal entries are units.
The scale isometry belongs to the congruence subgroup and sends the level
vector at $b'$ to the right translate of the one at $b$. Applying this
argument also to the inverse unit gives equality of the orbit preimages.
For integral $b,d$ with $e(b'-d)=b'-d$, set $a=\sigma(b'-d)$.
Under the symmetry and pivot hypotheses of
`IsPlaneCongruenceLevel.transport_preimage`, the shift takes the orbit at
$b'$ to that at $d$ with exact preimage, so the preimage of the latter
under the composite is the orbit at $b$.
