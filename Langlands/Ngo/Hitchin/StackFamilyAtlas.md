# From scheme presentations to connected families of isomorphism classes

The group of components in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.10, p. 71, concerns a stack. To compare it with a quotient by
connected families one needs to pass from a scheme presentation of the
stack to the topology of its classes. The construction here is general and
uses `Stacks.isoClasses`, the presheaf before sheafification.

Suppose $\xi$ on $U$ gives a smooth surjective presentation in the sense
of `Stacks.IsSmoothSurjectivePresentation`. Over a test object $\eta$ on
$T$, the scheme $P$ representing the point fibre classifies maps into $U$
together with an isomorphism between the two restricted objects. Its
projection to $T$ is smooth and surjective. `familyOverlapOfPointFiber`
uses the identity of $P$ to obtain the map to $U$ and the equality of
classes on $P$. Conversely an equality of restricted classes on $W$
supplies an isomorphism. Regard $W$ as a scheme over $T$ and transport
that isomorphism along the identity of its underlying scheme. The point
fibre equivalence now produces a map to $P$, and naturality of the first
projection identifies its composite to $U$ with the original map. The map
to $T$ agrees by construction. The lift need not be unique because an
isomorphism was chosen.

`familyAtlasOfPresentation` applies this argument to a representative of
each test class. The scheme chart is still $U$, so `exists_familyAtlas`
preserves local finite type over the base. If the base is the spectrum of
an algebraically closed field and the chart is locally of finite type,
`isoClassesComponentsEquiv` applies `FamilyAtlas.componentsEquiv` over any
algebraically closed extension. The forward map sends a connected-family
class to the connected component of its geometric point, for the final
topology of all scheme families. The module assumes the presentation and
does not assert that the presheaf of classes is representable.
