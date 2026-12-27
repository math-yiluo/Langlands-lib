# Computing lifted conjugation in a central extension

`IsCoverProjection K r f p j` packages point identities used to compare
Kaletha's relation for $p:A\to G$ with projection to a cocenter. Here
$r:P\to G$, $f:P\to S$, and $j:A\to P$. On $K$-points, $rj=p$, $j$ is
injective with image $\ker f$, and every preimage of a central point under
$r$ is central. Every $x\in P(K)$ has the form $c j(t)$ with $c$ and $r(c)$
central in their respective point groups. These conditions are derived from
the properties of a central extension needed to work with the definition
`IsLiftedConjugate` in `Rigid.Abelianized`.

`exists_coverProjection` supplies such a $j$ over an algebraically closed
field $K$ when $P$ is connected reductive with simply connected derived
group $D$, $f$ is the fppf quotient by $D$, $p$ is the simply connected
derived cover of $G$, and $r$ is surjective both on schemes and on
$K$-points with central kernel. The map on derived groups is a central
isogeny. The central cover universal property identifies $A$ with $D$ over
the derived group of $G$, giving $j$. The kernel identity follows from the
quotient. Central times derived decomposition in $P$ and point surjectivity
of $r$ give the last condition. For centrality of lifts, the argument of
`Rigid.AbelianizedBijectiveProof` promotes centrality on geometric points to
scheme centrality using equality of local group automorphisms. Commutators
with a lift thus land in the central kernel, and the second center theorem
for connected reductive groups makes the lift central.

`IsCoverProjection.conjugate_iff` identifies `IsLiftedConjugate p (r x) a b`
with $j(b)=x j(a) x^{-1}$. Indeed, if $r(x)=c p(t)$ with $c$ central, then
$x j(t)^{-1}$ is central, and conversely one may use a central decomposition
of $x$ and the injectivity of $j$.
