# Descent along a cover and an auxiliary extension

`DescentStatement` gives the algebraic change of functions in Kaletha,
*Covers of reductive groups and functoriality*, §4.7, pp. 69–70, and its
one-dimensional representation analogue. It includes the descent and
auxiliary transformation law on the right of Proposition 4.5.1 in
Remark 4.5.2, p. 65, conditional on the two restrictions of the character
and anti-genuineness. The source is `kaletha-covers-2209-14357-v2`,
SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

Write $C:E\to B$ for the cover with kernel $A$, and $P:D\to B$ for
the auxiliary extension with kernel $Z$. For instance, in §4.5 take
$E=H(F)_x$, $D=H_1(F)$, $B=H(F)$ and $Z=Z_1(F)$. Both maps are
surjective in `GroupExtension`. Only exactness is needed for this step.
The fibre product `Langlands.GroupTheory.Pullback` takes pairs $(e,d)$
in that order. With the inclusions of the kernels understood,
`IsComparingCharacter C P χ lam μ` requires
$$
  \mu(a,1)=\chi(a),\qquad \mu(1,z)=\lambda_1(z)^{-1}.
$$
Here `lam` denotes the Kottwitz–Shelstad $\lambda_1$, inverse to the
Langlands–Shelstad $\lambda$ as specified in Remark 4.5.2.

`genuineSpace C χ` consists of complex functions with $f(ae)=\chi(a)f(e)$.
For `antiGenuineSpace C χ` the multiplier is $\chi(a)^{-1}$.
The linear equivalence in the statement takes anti-genuine functions on
$E$ to $\lambda_1$-anti-genuine functions on $D$ by
$$
  L(f)(d)=f(e)\mu(e,d) \qquad(C(e)=P(d)).
$$
In particular the product is independent of the lift $e$, and replacing
$d$ by $zd$ changes it by $\lambda_1(z)^{-1}$. The condition of vanishing
outside the preimage of any subset of $B$ is preserved in both directions.
Thus a function on the inverse image of the strongly regular locus can be
treated by extending it by zero. For `ExtensionCharacter`, a group
homomorphism with a prescribed kernel character, the equivalence uses
$\xi(e)\mu(e,d)^{-1}$ and has kernel character $\lambda_1$ on $D$.

These assertions concern all functions and abstract characters. Construction
of $\mu$, analytic conditions on test functions and comparison with the
classical transfer factor are separate questions.
