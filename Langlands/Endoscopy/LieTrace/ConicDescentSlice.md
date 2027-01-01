# A local density criterion on an orthogonal slice

In `motion`, write $S(p,y)=p+y$ and use the affine coordinates
$E(p,y)=s+S(p,y)$. For translations along $P$ the desired chart in these
coordinates is the identity. Otherwise choose a linear $j:P\to Y$ with
$[j(p),s]=p$. The chart is
$$
  q(p,y)=E^{-1}\big(\exp(\operatorname{ad}j(p))(s+y)\big).
$$
Strict differentiation of the operator exponential at zero and of its
application gives $y+[j(p),s]=S(p,y)$ before applying $E^{-1}$. Thus the
derivative of $q$ is the identity and $q(0,y)=(0,y)$. For small $p$ the
ambient exponential is the given inner symmetry by uniqueness of the
series sum. In the affine coordinates it acts isometrically by `exp_norm`
on differences. The conjugated translations have the same property.

`density` uses this chart to obtain `Boxes` and a density lifting implication.
In the orthogonal splitting, both restricted pairings are nondegenerate.
The transverse distribution has `InnerGerm` by `inner`. It satisfies
`ConicTestVanishing` by `conic`, using the closed, scalar-stable triple
cone and the assumed cone inclusion on the slice. The criterion in lower
dimension now gives a density at zero on the slice. Lifting it gives one
in the linear coordinates, and transport by $E$ gives one at $s$. Translation
preserves the linear image of the product Haar measure. `changeHaar` adjusts
the density to the specified measure using uniqueness of Haar measure,
with integrability preserved under finite rescaling.
