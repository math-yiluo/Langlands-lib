# Compact double cosets and central convolution

This is a measure normalization lemma for the local insertions in the trace
comparison. The compact Hecke algebra integrates on a group $G$, while the
central spherical algebra sums over cosets in a group $Y$ identified with
$G$ by a multiplicative equivalence $e$. Let $K$ be compact open in $G$,
$L=e(K)$, and let $\zeta:C\to Y$ have central image. Write $\chi$ for the
central character and $d$ for a homomorphism from $Y$ to a group.

`kpTraceCentralKernel` requires that $d$ be trivial on $L$ and that
$d(\zeta(c))=1$ and $\chi(c)=1$ together imply $\zeta(c)\in L$. It is
designed for the degree obtained from the determinant on the linear group
or the projected determinant on a cover.

For $a\ne 0$, let $\varphi$ be a spherical coset function based at $e(g)$
with value $a$, and $\psi$ any spherical function of the same character.
Under the above hypotheses `kpTraceInsert.doubleCoset` proves

$$
 \frac{a}{\mu(K)}\int_{KgK}\psi(e(x)^{-1}y)\,d\mu(x)
   = (\varphi\star\psi)(y),
$$

where $\mu$ is left Haar and $\star$ is `sphericalConvolution`.

The proof of `kpTraceDoubleCoset_sum` first projects the compact double
coset to the discrete space $G/K$. For any indexing map whose fibres on
$KgK$ are precisely the left cosets of $K$, the image is finite and each
fibre has mass $\mu(K)$. Integrating the finite sum of the weighted fibre
indicators gives the normalized sum formula.

For the map to $Y/(L\vee\zeta(C))$, equality of indices means that the
images differ by right multiplication by $k\zeta(c)$ with $k\in L$.
The degree and the nonzero value of $\varphi$ are constant on $Le(g)L$.
Thus $d(\zeta(c))=1$ and $\chi(c)=1$, so the kernel condition puts
$\zeta(c)$ in $L$. This is `kpTraceCentralKernel.separate`. The support
condition on $\varphi$ ensures that these indices cover the summand's
support. Finally `sphericalSummand_eq_of_mk_eq` allows evaluation at
$e(x)$ in place of the chosen quotient representative.
