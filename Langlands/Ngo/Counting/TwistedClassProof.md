# The torsion class and its character weight

`Langlands.Ngo.Counting.twistedClass` proves `TwistedClassStatement`.
Write \([p]\) for `twistClass σ p` in the coinvariants of the abelian
acting group \(P\). The element \(p\sigma(p)^{-1}\) belongs to the image
of `twistChange σ` by construction. Its class is therefore trivial, so
\([\sigma(p)]=[p]\).

Fix a twisted point \((m,p)\), so \(p\cdot\tau(m)=m\). The induction
`steps` gives, for every \(n\geq 0\), an element \(q\) satisfying both
\[
 q\cdot\tau^n(m)=m,\qquad [q]=[p]^n.
\]
At zero take \(q=1\). For the successor take \(p\sigma(q)\).
Equivariance gives
\[
 (p\sigma(q))\cdot\tau^{n+1}(m)
   =p\cdot\tau(q\cdot\tau^n(m))=p\cdot\tau(m)=m,
\]
and the class is \([p][q]=[p]^{n+1}\). At a positive period \(n\) of
\(m\), this \(q\) fixes \(m\) and hence has finite order. The quotient
map preserves finite order, so \([p]^n\) has finite order.
`IsOfFinOrder.of_pow` now gives finite order of \([p]\) since \(n\ne 0\).

The weight `cl` assigns this torsion element to the object. An arrow
labelled \(h\) replaces \(p\) by \(hp\sigma(h)^{-1}\). Its class is
unchanged because the coinvariants are abelian and
\([h]=[\sigma(h)]\). Equality of the underlying classes implies equality
in the torsion subgroup.

Finally, let \(\chi\) be any extension of a character \(\kappa\) of the
torsion subgroup to the coinvariants, with values in \(K^\times\) for a
field \(K\). The relation \([\sigma(p)]=[p]\) makes the pullback of
\(\chi\) invariant. At each object \(x=(m,p)\), the extension hypothesis
applied to `cl.val x` gives \(\chi([p])=\kappa(\mathrm{cl}(x))\).
Taking values in \(K\) and using function extensionality identifies
`twistWeight` with `classWeight` for every such extension.
