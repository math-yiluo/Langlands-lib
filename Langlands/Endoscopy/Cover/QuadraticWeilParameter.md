# Character parameters for the quadratic relative Weil group

Let $E=F[\sqrt d]$, let $T$ be the norm-one group, and write $H(x)=x/\bar x$.
Use the crossed product `Relative d u` of `EndoscopicSL2Weil`, with flip $j$
acting by conjugation on $E^\times$ and satisfying $j^2=u$. The action of $j$
on the dual torus is inversion. The coordinate on the dual torus is evaluation
at the cocharacter $1$.

For a character $\theta$ of $T$, `relativeParameter` assigns the same dual
point to $x$ and $xj$. Its coordinate is $\theta(H(x))$. This is the explicit
inverse construction for the algebraic base change calculation in
`QuadraticWeilPairing`, following the norm-one torus convention of
Langlands–Shelstad, *On the Definition of Transfer Factors*, §§1.1 and 3.5.
The construction uses abstract group characters and cocycles throughout.

* `relativeParameter_cocycle` follows by multiplying in the crossed product.
  Conjugation inverts $H(x)$, and $H(u)=1$ removes the scalar in the product
  of two elements of the odd coset.
* For $F$ of characteristic zero and $d$ nonsquare, `relativePair_parameter`
  recovers $\theta$ by surjectivity of $H$.
* Assume also `LocalClasses d` and that $u$ is a non-norm. Then
  `relativeParameter_pair` recovers any dual cocycle $c$ up to a coboundary.
  On $E^\times$ this follows from `relativePair_apply`. Choose $t$ with
  coordinate a square root of the inverse coordinate of $c(j)$. The coboundary
  $w(t)t^{-1}$ equals $c(j)$ at $j$ and is trivial on $E^\times$. The cocycle
  law now gives the equality on $xj$. `relativePair_eq_iff` gives both directions
  by restricting back to $E^\times$.
* For `IsChi d χ`, the identity $\chi(H(x))=\chi(x)^2$ and `chiValue_eq`
  identify the parameter for `inverseRestriction χ` with the inverse of the
  LS cochain in this coordinate (`relativeParameter_chi`).
  `relativePair_chi_iff` gives the resulting test for an arbitrary dual cocycle.
