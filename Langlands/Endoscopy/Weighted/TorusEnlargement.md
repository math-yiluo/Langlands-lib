# Enlarging the complex in both degrees

`TorusEnlargement` is an auxiliary construction for the pairing of
Mœglin–Waldspurger I.6.3(13). Its purpose is to allow lifts such as
the [residual arguments](ResidualLift.md) in the point coordinate while
retaining the two cochain equations. It works for abstract abelian groups.

Given $C=[U\to V]$, adjoin a group $A$ in both degrees, with identity
differential on $A$. The actions in degree zero and degree one are
respectively

$$
 (u,a)\longmapsto (\sigma u\,L_\sigma(a),\sigma a),\qquad
 (v,a)\longmapsto (\sigma v,\sigma a\,R_\sigma(v)).
$$

The composition laws on $L,R$ give actions. The conditions $dL=1$
and $Rd=1$ make the differential equivariant. `point` retains $A$
only in degree one, and `cochain` only in degree zero.

For $x=(f,v)$ with $\sigma a\,R_\sigma(v)=a$, `liftPoint` replaces
$v$ by $(v,a)$. After inclusion in `full`, multiply by the boundary
of $(1,a^{-1})$. This gives `reduce` with point $(v,1)$ and cochain

$$
 \sigma\longmapsto(f(\sigma)/L_\sigma(a),a/\sigma a).
$$

On another complex $D$ with enlargement $H$, `remove` divides the
enlarged cochain of $y=(t,s)$ by $u$, and uses the point $(s,1)$.
The cycle test requires $(u,1)$ to be a cycle in `H.cochain`, and
the inverse second component of $u(w)$ to equal $R^H_w(s)$.
Both constructions require regularity of the resulting cochains.

`pair` assumes pairings on the original, intermediate and full complexes
with the two indicated naturality properties. First use the projection
from `point` and the inclusion into `cochain`. Bilinearity extracts the
pairing of the lifted point cycle with $(u,1)$. On the remaining factor
use inclusion from `point` into `full`, dual to projection from `full`
to `cochain`, and invariance under the boundary above. The remaining
factor is the pairing of `reduce` with `remove`.
