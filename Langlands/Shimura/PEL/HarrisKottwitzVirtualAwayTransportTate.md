# Transport of the adelic Weil form

For an abelian scheme with test object and prime-to-\(p\) scalar comparison,
`endAction` bundles the rational endomorphism action on the away Tate module
as a rational algebra homomorphism to endomorphisms linear over
\(R=\mathbb A_f^p\). The algebra laws follow on vectors from the rational
Tate action. Commuting rational endomorphisms give commuting maps.

For a rational homomorphism \(\lambda\) into the dual, write \(B\) for
the Weil pairing along \(\lambda\). By composition of Tate maps, the
form along \(\lambda b\) is \(B(x,by)\). If \(a^\vee\lambda=\lambda b\),
`adjoint_form` gives \(B(ax,y)=B(x,by)\) by rational Weil functoriality
and the same composition law.

Suppose a commutative rational algebra acts on the scheme up to isogeny,
with the adjoints given by an endomorphism \(\sigma\) of that algebra.
In `transport_form`, assume a tensor unit \(z\) and a scalar unit \(s\)
realize the changes \(b_w\) as the components of
\(s(1\otimes a)\sigma(z)z\). After trivializing the Tate twist by
\(l\), apply `reframe_pairing` to \(l\circ B\). For any
\(q\in\mathbb Q^\times\), the twist trivialization \((s/q)l\) then
identifies the component of the form along \(\lambda(qa)\) on
\((zx,zy)\) with that of the form along \(\lambda b_w\) on \((x,y)\)
trivialized by \(l\). This uses the compatibility of rational scalars
with the adelic module structure.

This formalizes a derived transport step for Kottwitz, *Points on some
Shimura varieties over finite fields*, JAMS 5 (1992), proof of Lemma
18.1, pp. 439–440, especially the change of polarization on p. 440.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
