# Transporting the cells and stabilizers

`openHeredity` proves `OpenHeredityStatement`. For $p\in P$ put
$F_p(y)=p e(y)$. These open maps cover $G$, so one can test openness by
all their inverse images. In particular $P$ is closed because every
$F_p^{-1}(P)$ equals $B$. The image of $e$ is an open, hence closed,
subgroup, so $e$ is a closed embedding and $U=e(V)$ is closed. The
isomorphism $V\simeq U$ is a homeomorphism by the embedding property.
Transport the compact subgroups and the open character kernel along it.
If $C\subset H$ is compact with $H=BC$, then $e(C)$ is compact and
$G=Pe(H)=Pe(C)$ by the cover.

The key identity is $F_p^{-1}(P e(w) U)=B w V$. Indeed, writing
$p e(y)=a e(w)e(v)$ gives $e(y(wv)^{-1})=p^{-1}a\in P$.
The converse follows from the lift $(b,v)\mapsto(p i(b),e(v))$.
Thus the images of the old representatives give a disjoint cover and
open initial unions. To prove openness of an orbit map onto its image,
take an open set in $P\times U$ and a point $(p,e(v))$ in it. Pull the set
back along the lift, then use openness on the small cell. The resulting
neighborhood of $wv$ is the intersection of the small cell with an open
set $O\subset H$. The intersection of $F_p(O)$ with the large cell is
open there and lies in the desired image by the inverse image identity.

At the open representative, a stabilizer equation forces the parabolic
element to be $i(b)$ with $b=wv w^{-1}$. Compatibility of the projections
and characters transfers the character equation. Surjectivity of $j$
transfers the assertion that the stabilizer reaches all of $N$. Away from
the open cell, transport a detecting pair at $y$ to
$(p i(b)p^{-1},e(v))$ at $F_p(y)$. Its projection and normalization
character remain trivial under conjugation, and the unipotent character
remains nontrivial.
