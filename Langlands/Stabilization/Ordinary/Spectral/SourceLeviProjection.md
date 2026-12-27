# A common central subgroup for a source Levi

In the local argument of Arthur, *A stable trace formula III*, §4,
proof of Lemma 4.3, pp. 56–57, the heights of the central subgroup
enter the quotient of the Levi height lattice. Compare the central
integrals in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.2.2 after (1), pp. 957–958, and the
height compatibility of VIII.1.6 (3), p. 948. This construction
provides the `CentralHeightProjection` used for compactness along
central translates.

Let $L$ be a source Levi with group embedding $i:M(F)\to X(F)$
and affine embedding $j(m)=i(m)z$. For a central subgroup $C$ of
$X(F)$ take `sourceLeviSubgroup` to be $Z=i^{-1}(C)$. Injectivity of
$i$ gives centrality of $Z$. If $C$ is closed, so is $Z$ by
continuity. Multiplication by an element of $Z$ preserves the common
regular locus because $j(wm)=i(w)j(m)$ and multiplication by the
central element $i(w)$ preserves ambient regularity.

Assume the ambient twist is the identity and fix one common regular
point. At this point `lift_center_at_regular` lifts every element of
$C$ to $Z$. The restriction of $i$ is a continuous group isomorphism
onto $C$. To prove its inverse $s$ continuous, use the closed
embedding from the parabolic chart on the Levi space times the
unipotent subgroup. Under this embedding the map $c\mapsto(s(c),1)$
becomes $c\mapsto cz$, which is continuous. Projection onto the first
factor proves continuity of the inverse. The resulting topological
group isomorphism is `sourceLeviCenterEquiv`.

Assume also that the fibres of the linear height on $C$ are compact.
`sourceLeviProjection` uses the affine `Weighted.leviHeight` on the
logarithmic images. Its linear part sends the height of $s(c)$ to
the height of $i(s(c))=c$ by `leviHeightLinear_point`. Adding the
constant height of $z$ gives the required translation identity.

When the Levi twist is also the identity,
`ordinarySourceLeviProjection` first inverts `ordinaryLogEquiv` on
the Levi. The linear heights correspond by `ordinaryLogEquiv_linear`.
At a regular point $m$ the new projection sends the valuation height
to the logarithmic height of $j(m)$ by `leviHeight_point`. Finally
`sourceLevi_compact_fibre` applies `CentralHeightProjection.compact_target`
to obtain compactness of each valuation fibre on $Z$.
