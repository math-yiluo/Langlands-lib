# The simple twisted datum with symplectic dual

Let $F$ be a number field and $n>0$ even. `IsPinnedGL` specifies the split
extension $GL_n(\mathbb C)\times\Gamma_F$ and the [pinned involution](EvenGLFixed.md)
$\theta(g)=J\,{}^tg^{-1}J^{-1}$ of Arthur (1.2.1) p. 9.
Use [SimpleTwist](SimpleTwist.md), so the cocycle is trivial and
$\tilde s$ is the twist itself, represented by the block interchange.
This is the case with only a symplectic summand in Arthur §1.2 pp. 10–12.
The connected dual group is the symplectic group on $n$ coordinates,
corresponding to split $SO_{n+1}$.

`EvenGLDatumStatement` asserts existence of such a realization and
requires the following identifications for every realization. Write
$d(x)=\operatorname{diag}(x,\theta(x))$. The endoscopic extension is
\[
 \{(d(x),\sigma):xJ\,{}^tx=J,\ \sigma\in\Gamma_F\}.
\]
The ambient centre is $\{d(zI_n): z\in\mathbb C^\times\}$ and the
endoscopic centre is $\{1,d(-I_n)\}$. Both are Galois fixed.
`SimpleGeometry` includes ellipticity, connectedness of the fixed ambient
centre $U$, and $V=\kappa_G=U^0\cap Z(\widehat H)$ for the fixed
endoscopic centre $V$. It also requires that the automorphisms form
$\widehat H U$, all acting by inner automorphisms, and that the two
quotients `AutModDual` and `centralQuotient` are connected.

The product description comes from the scalar condition on
$x\theta(x)^{-1}$. If this is $zI_n$, dividing $x$ by a square root of
$z$ makes it fixed by $\theta$. Thus the geometric terms in Arthur's
formula following (3.2.6) p. 137 are the barred order $|V/(V\cap U)|$
and outer order $|O|$ in
$\widetilde\iota(n,H)=\tfrac12 |V/(V\cap U)|^{-1}|O|^{-1}$.

## Source

- `arthur-2013-endoscopic-classification`, §1.2, printed pp. 9–12, (1.2.1), §3.2, printed pp. 133, 135–137, (3.2.2) and (3.2.4)–(3.2.6), SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
