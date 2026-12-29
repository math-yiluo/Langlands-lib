# Transport of measured orbital quotients

`Langlands.Endoscopy.Classification.LocalGroup.orderedComponent` proves
[OrderedComponentStatement](OrderedComponent.md). It constructs the
[measured presentations](OrderedDescent.md) `Ambient` and `OnLevi` with
the given family of ordinary orbits. The key point on the outer component
is that the orbit point itself supplies a representative of the nontrivial
component in its centralizer.

## The map on quotients

Write $L^\circ$ for the specified open identity subgroup of $L$. In the
ambient case take $D=H$, $B=L^\circ$ and $\iota:H\hookrightarrow L$.
For a Levi take $D=M$, $B=M\cap L^\circ$ and $\iota=\mathrm{id}_M$.
In both cases let $j:B\hookrightarrow D$ be the open inclusion. Fix one
term of the row with point $x$ and prescribed ordinary orbit point $a$.
Calibration gives $x=\iota(a)$.

Let $S$ be the packet stabilizer of $x$ in $B$ and $Z=Z_D(a)$. The
stabilizer equation $bxb^{-1}=x$ says that $b$ commutes with $x$.
By injectivity of $\iota$ this is equivalent to $j(b)^{-1}a j(b)=a$.
Thus $S=j^{-1}(Z)$. The induced map is
$$
  S\backslash B \longrightarrow Z\backslash D,\qquad Sb\longmapsto Zj(b).
$$

To see that every $Zg$ occurs, view $D$ inside $L$ via the subgroup
inclusions, also in the Levi case. If $g\in L^\circ$, then $g$ already
lies in the image of $j$. This covers all $g$ when $H=L^\circ$.
Otherwise, for $g\notin L^\circ$, the hypotheses give $[L:L^\circ]=2$
and $a\notin L^\circ$. By `Subgroup.mul_mem_iff_of_index_two`,
$a^{-1}g\in D\cap L^\circ$. Taking $j(b)=a^{-1}g$ gives
$g j(b)^{-1}=a\in Z$. The same argument works in $M$ with the index
hypothesis solely on $L$.

## Measures and orbit maps

The [quotient homeomorphism](../../Group/OpenHomLeftQuotient.md)
`leftQuotientHomeomorphOfOpenHom` now applies. Each ordinary orbit supplies
second countability of $D$, hence of $B$ by the embedding. The packet term
supplies the Borel structure on its quotient, and `TwistedSpace` supplies
the one on the ordinary quotient.

After substituting $S=j^{-1}(Z)$, the homomorphism in `CalibratedRow`
equals the restriction of $j$ to $S$ by equality on underlying elements.
The calibration therefore gives the required restriction of centralizer
Haar measure and compatibility with the packet quotient measure. For
$B\subseteq H\subseteq L$, `Measure.comap_comap` identifies successive
restrictions of the ambient Haar measure with direct restriction to $B$.
For the Levi, `Cut.measure` restricts the specified measure on $M$ directly.
The ordinary orbit supplies closedness of $Z$ and compatibility of the
ordinary quotient measure. Thus the [quotient measure transport theorem](../../Analysis/Local/OpenHomQuotientHaar.md)
`IsCompatible.mapLeftQuotientMeasureOfOpenHom_eq` identifies the pushforward
with that measure.

Finally `ActionOrbital.orbitFunction` uses the inverse action, so the packet
map on $Sb$ has value
$$
  b^{-1}xb=\iota\big(j(b)^{-1}a j(b)\big).
$$
For any $g$ with $Zg=Zj(b)$, applying `TwistedSpace.orbitFunction` to this
coset equality replaces $j(b)$ by $g$ in the right hand side. This proves
the orbit map identity for every representative as required by `Measured`.
