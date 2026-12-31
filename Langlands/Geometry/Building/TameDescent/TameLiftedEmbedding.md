# Compatibility of a fixed-point embedding with unramified lifts

`TameLiftedEmbeddingStatement` isolates the identification of building points
needed to compare the groups in `TameLiftedGroupsStatement`. It is a derived
compatibility motivated by the reduction to maximal unramified fields in
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.9.1,
Theorem 12.9.2 and Proposition 12.9.4, pp. 463–465, and the use of unramified
lifts in §9.8.2, pp. 375–376.

Take a valid building assignment, a finite Galois extension of nonarchimedean
local fields $l/F$ and their maximal unramified extensions $L/l$ and $K/F$,
with compatible towers through $l$ and $K$ into $L$. For a connected reductive
affine $F$-group $G$, suppose we have a Galois building action over $l/F$ and
an embedding $j$ satisfying `IsTameDescentEmbedding` with parameter $e$.
Take any comparison tori and apartment lifts $A,B$ for the buildings over
$F,l$ respectively. Write $a,b$ for their maps of reduced buildings.

The integer order on $L$ is invariant on units under $\operatorname{Gal}(L/K)$.
There is an action $\tau$ of this group on the upper reduced building of $B$
by chart isomorphisms. Its point-group action is coefficient conjugation on
$(G_K)_L$ transported to $(G_l)_L$ by identifying both with $G_L$.

Let $I$ be any injection of the upper building of $A$ into that of $B$,
equivariant for scalar extension along $K\to L$ under this identification,
with image the $\tau$-fixed points. Suppose it maps each translated apartment
affinely into some translated apartment. Then
$$ I(a(y)) = b(j(y)) $$
for every point $y$ over $F$. This assertion does not require a separate
tameness hypothesis or assert existence of $I$. Its role is to identify
the points once a comparison of the upper buildings has been constructed.
