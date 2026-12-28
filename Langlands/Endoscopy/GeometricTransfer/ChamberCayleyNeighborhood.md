# Sector neighborhoods of a simple wall ray

This is a local step in the chamber comparison motivated by
Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123.
It gives a sufficient condition for the source identity in `Wall.Comparison`
for an ordinary connected real group.

For a finite arrangement `W`, let $v$ be on just one wall $i$ and in the
closure of a sector $c$. At every $t v$ with $t>0$, points sufficiently
close and off wall $i$ belong to $c$ provided their sign at $i$ agrees
with $c$. Indeed `Walls.sign_of_closure` determines each nonzero sign
at $v$ by the closed half-space containing the sector and the definition
of closure. Positive dilation preserves those strict inequalities, and
continuity preserves them simultaneously in a neighborhood by finiteness.
This proves `Walls.sector_near`. Hence two distinct such sectors have
opposite signs at $i$ (`Walls.opposite`).

`Cayley.SectorValue` says that for all sufficiently small $Z$ with $MZ$
in a given open sector and $x\exp Z$ regular on the rho cover, the
invariant integral there equals $a f(MZ)$. Here $M$ is real linear and
$a$ is a constant complex scalar. If $MX=v$, `SectorValue.near` substitutes
$tX+Z$ and uses the cover exponential addition law and `Walls.sector_near`.
The neighborhood of $Z=0$ may depend on $t$.

For `RootRay.source`, the wall form pulls back by $M$ to the imaginary
part of the distinguished root $\alpha$. Its character is one along the
ray. At any regular displacement $Z$, `regular_im_ne` shows that
$\operatorname{Im}\alpha(Z)\ne0$. Indeed vanishing forces the imaginary
root to vanish on $Z$, keeping its character one, which contradicts
regularity for whichever of $\alpha,-\alpha$ is positive. Applying the
preceding result to the two sectors with the same $a$ now selects the
correct function by the sign of the displacement. The two regular value
identities themselves are hypotheses.
