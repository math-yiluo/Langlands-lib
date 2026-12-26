# Realizing the subgroup of agreement as a norm group

`PadicNorm.realize` proves `PadicNorm.Statement`, the p-adic norm
construction in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.9, pp. 1252–1253, with the subgroup of
agreement described in `PadicNorm`.

Write \(v\) for the integral order on \(K\). The character
\(\eta(b)=2^{v(b)}\) is continuous since the order is continuous into
the discrete integers. It is trivial on integral units and invariant
under field automorphisms over \(F\). Also \(|\eta(p)|>1\).
Since every automorphism fixes \(p\), equivariance of \(\chi\) makes
\(\chi(p)\) a fixed point, and the hypothesis \(d\chi=1\) puts it in
\(\ker d\).
Apply `FixedPower.powers` to this point and \(\eta(p)\), obtaining a
positive integer \(n\) and a continuous homomorphism \(\phi\) into the
fixed points in \(\ker d\) such that
\(\phi(\eta(p))^n=\chi(p)^n\).

Set \(H=\ker(\chi/(\phi\circ\eta))\). The first part of
`FixedPower.powers` makes \(H\) open. To apply it, `nonarch` obtains
a basis of open subgroups of \(K^\times\) from total disconnectedness
and local compactness by van Dantzig's theorem. Invariance of \(\eta\)
and the fixed image of \(\phi\) make \(H\) Galois stable.

The lemma `index` separates the index of \(H\) into the index of
\(H\ker v\) and the index of \(H\cap\ker v\) in \(\ker v\).
The first is finite because \(v(H)\) contains the nonzero integer
\(v(p^n)\). The second is finite because the quotient of the compact
kernel by the open subgroup is compact and discrete.

Finally `extension_of_stable` applies local class field theory
(`normSubgroupExistence`) to \(H\). For each automorphism of the
algebraic closure over \(F\), normality of \(K/F\) gives its restriction
to \(K\). Transport of the norm subgroup along these two automorphisms
shows that the conjugate abelian extension also has norm subgroup \(H\).
Uniqueness in the algebraic closure gives equality of the fields, hence
normality over \(F\). Separability follows from characteristic zero.
