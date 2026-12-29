# The principal character on the binary test

The two inducing representations are smooth by openness of the kernels of the character and its inverse pulled back by determinant. They are admissible by finite dimensionality. The multiplication equivalence `PiTensorProduct.constantBaseRingEquiv` identifies the tensor of the two lines with a line. On pure tensors the action of $(a,b)$ becomes multiplication by $\chi(a)\chi(b)^{-1}$. Induction on tensors extends the formula to every vector. Thus if $U\subseteq\ker\chi$, the entire line is fixed by the ratio level $W$ of `BinaryLeviLevel`.

`Character.distribution_subgroupIndicator` evaluates the character on $1_W$ as $\mu_M(W)$ times the dimension of this fixed space. `BaseChange.distribution_leftTranslate_of_scalar` multiplies this by the scalar of the translating element. Applying these facts to `constantTerm_translates` gives the Levi character on the normalized constant term as
\[
 r z\,\mu_M(W)\bigl(\chi(t)+\chi(t)^{-1}\bigr),\qquad r=\mathrm{factor}(t).
\]

The proof takes Haar measures of mass one on the integral maximal compacts in the general linear group and the Levi. `BaseChange.InducedRotationCosetTrace.distribution_normalizedProductInduced` gives the ordinary van Dijk formula for these measures, so the last display also evaluates the compact-normalized induced trace. Haar uniqueness and `BaseChange.distribution_smul_measure` multiply it by $\mu(K)$ for the actual general linear measure $\mu$. Substitution of $z=d/(2r\mu(K))$ and $d\,\mu_M(W)=1$ leaves half the sum of the two weights. The argument imposes no distinctness or unitarity on the characters.

For the ordinary character formula see van Dijk, *Computation of certain induced characters of p-adic groups*, Math. Ann. 199 (1972). For the compact volume conventions compare Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non nulle*, II.4.5, p. 86, formula (2), as discussed in `TwistedVanDijkStatement`. The Lean argument uses the ordinary induction theorem directly.
