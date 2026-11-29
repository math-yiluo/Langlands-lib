# Quotient of the quadratic first twist by a lifted subgroup

Let `D : FirstTwistData A L` specify a [quadratic first twist](FirstTwist.md)
with character group
\(C=\operatorname{Hom}(L/M,\mathbf C^\times)\) and first-twist extension
\(E\). Suppose \(R\) is a subgroup of \(A\) and the pairing \(h(r,s)\)
is one for all \(r,s\in R\). Then \(c_1(r,s)=1\), so the standard
section restricts to a homomorphism `subgroupSection` sending \(r\) to
\((1,r)\). The projection of this lift is the subgroup inclusion.

Under \(h(b,a)=h(a,b)^{-1}\), the first-twist extension is abelian. The
range of `subgroupSection` is therefore normal, and `QuotientExtension`
is the abelian group quotient by that range. Its homomorphisms
`quotientMap`, `quotientInclusion` and `quotientProjection` are
\[
  x\longmapsto [x],\qquad \chi\longmapsto[(\chi,1)],\qquad
  [(\chi,a)]\longmapsto [a]\in A/R.
\]
The projection descends because the lifted elements project to \(R\).

The coefficient inclusion is injective because every lifted element
has first coordinate one. The projection is surjective because the
class of \((1,a)\) maps to the class of \(a\). To prove exactness, take
a representative \(x=(\chi,a)\) of a class in the kernel. Then
\(a\in R\), and the factorization \(x=(\chi,1)(1,a)\) shows that its
class equals the image of \(\chi\). Every element of the character group
maps into the kernel, since its representative projects to one.

This is the group-theoretic construction of Gan and Gao's global first
twist. In their application \(A\) consists of idele power classes and
\(R\) is the image of the diagonal rational units. The product formula
makes the pairing trivial on \(R\times R\), giving the hypothesis for
the lift above.

Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §5.2, printed
pp. 213–214 (PDF pp. 231–232), and §13.2, printed p. 244 (PDF p. 262).
Registered source `gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
