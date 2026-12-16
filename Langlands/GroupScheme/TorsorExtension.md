# Extension of structure group

For a homomorphism \(\varphi:H\to G\) over a scheme \(S\), an \(H\)-torsor
\(P\) and a \(G\)-torsor \(Q\), `FppfTorsor.Along φ P Q` consists of
a map \(i:P\to Q\) satisfying \(i(hp)=\varphi(h)i(p)\). The torsors
are fppf torsors with left actions. These maps compose, pull back, and
transport along isomorphisms of groups making a commutative square.
The pullback law follows by evaluating at points of the composite test
scheme over \(S\). These operations give the change of structure group
used on framed torsors in the single-disc setting of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.1.

Suppose \(G\) is flat and locally of finite presentation. The action
`Along.rightAction` of \(H\) on the regular \(G\)-torsor is
\(h\cdot g=g\varphi(h)^{-1}\), commuting with left multiplication.
For a map `i` as above, `Along.twist` realizes \(Q\) as the contracted
product. Indeed, \((p,g)\mapsto g i(p)\) is invariant under the diagonal
action and is \(G\)-equivariant. Retaining \(p\) as an additional
coordinate gives an isomorphism by simple transitivity of \(Q\) on
every test. Thus for two such maps along \(\varphi\), `Along.compare`
produces a compatible isomorphism of targets from any isomorphism of
sources by functoriality of contracted products.

For affine \(H,G\), `Along.exists_extension` takes the contracted product
existence theorem `TwistedTorsorStatement` as an explicit hypothesis.
It uses the product with the regular torsor and sends \(p\) to the class
of \((p,1)\). Invariance identifies the class of \((hp,1)\) with the
class of \((p,\varphi(h))\), proving equivariance.
