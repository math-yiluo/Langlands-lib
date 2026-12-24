# Principal comparison by regrouping measured orbital rows

`PrincipalRowTransferStatement` is a sufficient condition for the two matching equations in `PrincipalDescentStatement`. It isolates the finite comparisons of rational orbits and measures from analytic chart calculations. The construction follows the two successive `LieMatches` relations in `PrincipalRowsStatement` and uses `OrbitTransport` and `RowTransport` for individual rational classes.

Write \(R_{n,i}\) and \(D_{n,i}\) for the twisted and ordinary endpoint rows. Assume that for each fixed Lie test, eventually in \(n\) and simultaneously at all stable indices \(i\), the twisted transfer sum on \(P_n x\) is \(s q_n R_{n,i}(x)\), and the ordinary distribution \(SO_i\) on \(\pi M_n y\) is \(q_n D_{n,i}(y)\). In particular the first hypothesis has the form supplied by `SignedTransferRowsStatement` with \(q_n=(|t_n|^2)^{-r}\), where \(r\) is the common codimension. The second hypothesis concerns ordinary tests before multiplication by \(s\).

`RefinesRow` maps the terms of a finite list of rows to the terms of a single row. Each input point is conjugate to its image, with the Haar measure compatibilities of `OrbitTransport` for the identity automorphism. At each output term the weight is the sum, over its fiber, of the input weights multiplied by the respective list coefficients. The map need not be injective or surjective.

Let \((A,B)\) and \((B',C)\) be the families of Lie matching equations on \((X,Z)\) and \((Z,Y)\). Assume that eventually for every \(i\) there is a finite list of indices \((j_t,w_t)\) and scalars \((a_t,z_t)\), depending on \(n,i\), such that

* the rows \(A_{j_t}\) with coefficients \(a_t\) refine \(R_{n,i}\),
* `RowTransport` pairs the terms of \(B_{j_t}\) and \(B'_{w_t}\) under the identity actions with weight ratio given by \(\mathrm{wt}(B)=z_t\mathrm{wt}(B')\),
* the rows \(C_{w_t}\) with coefficients \(a_t z_t\) refine \(D_{n,i}\).

This allows repeated indices and the empty list. There is then one family of distributions \(U_{n,i}\) on \(Z\). For each first Lie match \((x,v)\), eventually \(P_n x\) matches \(v\) with these distributions under the twisted datum. For each second match \((v,y)\), eventually \(SO_i(\pi M_n(s y))=U_{n,i}(v)\) simultaneously for all \(i\). The criterion does not establish existence of Lie matches or identify the orbits and transfer factors for any particular datum.
