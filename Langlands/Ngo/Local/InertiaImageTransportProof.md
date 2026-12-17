# Proof of naturality and descent for the dual image

`inertiaImageTransport` proves [`InertiaImageTransportStatement`](InertiaImageTransport.md).
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), uses the image on coinvariants after Corollary 3.9.6 on pp. 52–53.
Here we derive functoriality and descent for that construction for arbitrary
abelian groups with actions. The dual identities hold over any commutative
base ring. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The projection $q$ from the original abelian group $M$ onto
$B=\operatorname{im}(M_I\to N_I)$ is surjective. Its dual is therefore
a closed immersion by `isClosedImmersion_restrictMap`.

For the naturality square, `inertiaImage_map_exists` composes $\beta$ with
projection to $N'_J$. The intertwining identity makes this map invariant
under $I$, so `Coinvariants.lift` induces a homomorphism $b:N_I\to N'_J$.
For every $m\in M$ the square $\beta f=f'\alpha$ implies
$b(q(m))=q'(\alpha(m))$ in $N'_J$. Surjectivity of $q$ now shows that
$b$ sends $B$ into $B'$ and determines this restriction uniquely.
This step only uses equivariance of $\beta$ because $B$ lies in the
**target** coinvariants. No equivariance of $\alpha$ is required.
For the resulting homomorphism $h:B\to B'$, `restrictMap_comp` dualizes
$h q=q'\alpha$ to $D(q)D(h)=D(\alpha)D(q')$ on diagonalizable group schemes.

Next restrict the actions to a normal subgroup $S$ of the ambient group
$I$. The induced action `toCoinvariants τ S` of $I$ on $N_S$ preserves
$B_S$ since the class of $f(m)$ goes to the class of $f(\rho(g)m)$.
`ambientImageAction` is the restriction of this action to $B_S$. Elements
of $S$ act trivially on the classes, so `QuotientGroup.lift` gives
`inertiaImageAction` on $I/S$. The formula on $q_S(m)$ determines the
representation by the two surjections $I\to I/S$ and $M\to B_S$. In particular,
`inertiaImageAction_proj` gives

$$\xi(\bar g)q_S(m)=q_S(\rho(g)m).$$

Applying `restrictMap_comp` to this equality of additive maps gives
$D(q_S)D(\xi(\bar g))=D(\rho(g))D(q_S)$.
