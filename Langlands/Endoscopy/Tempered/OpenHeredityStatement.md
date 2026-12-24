# Whittaker heredity along an open embedding

`InducedWhittaker.OpenModel B V P U` specifies an open group embedding
$e:H\to G$ with $B=e^{-1}(P)$, $G=P e(H)$ and an isomorphism $V\simeq U$
induced by $e$. Write $i:B\to P$ for `OpenModel.inc`. Both ambient groups
are topological groups in `OpenHeredityStatement`.

Let $q_0:B\to M_0$ and $q:P\to M$ be homomorphisms. Fix an isomorphism
$j:N_0\simeq N$ between the two Levi unipotent subgroups, and require
$q(i(b))=j(m)$ whenever $q_0(b)=m\in N_0$. The smooth characters used
for normalization must agree on $B$ via $i$. The ambient unipotent
characters must agree via $V\simeq U$, and the Levi unipotent characters
via $j$. Then `InducedWhittaker.Cells` for the small group implies
`InducedWhittaker.Cells` for the large group with these data.

This is a geometric step for the even orthogonal variant of the local
intertwining relation in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Remark D.2.2. In the setting
of the comparison of orthogonal and special orthogonal induction in
§2.1, the product hypothesis holds when the parabolic meets both components.
When it lies in the identity component the hypothesis fails. The statement
does not assert a multiplicity bound or a comparison of distributions.
