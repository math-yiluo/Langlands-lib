# Recovering the individual operators from a component average

`Langlands.Endoscopy.Tempered.supportedPowers` proves `SupportedPowersStatement`. The argument uses the character convention of AGIKMS §1.10 and the component restriction in §1.6. The rigidity of the average is an additional algebraic observation.

## The component projection

At the zero Arthur element the total weight over any occurring full class is the cardinality of its fibre, hence nonzero. In the cases where all tests are allowed, `CoTempered.PairedExtension.full_character` and `recover` immediately give the desired scalar.

For an even orthogonal group write $t$ for determinant twist and $p$ for the parity character at $\det s$. The permutation of reference occurrences induces an involution on the support, even if the permutation itself has longer cycles. Indeed its label is always $t(c)$, and $t^2=1$. Form

$$Z(c)=\frac{z(c)+p z(t(c))}{2}.$$

As $p^2=1$, this satisfies $Z(t(c))=pZ(c)$. For an allowed test, the character of $t(c)$ is $p$ times the character of $c$. Thus the summand with weight $Z$ is the average of the two original summands indexed by an occurrence and its image under the permutation. Reindexing gives the original sum. Now `full_character` applies to $Z$, and `recover` yields $Z(c_k)=b$ for the common sign $b$ in the fibre.

## Rigidity and passage to operators

Set $u=z(c_k)$ and $v=p z(t(c_k))$. The pairing is an additive character on the quotient of the binary component group, so $b^2=1$. If both norms are at most one, the parallelogram identity and $u+v=2b$ give $\lVert u-v\rVert^2=0$. Under the other hypothesis, apply the same projection at zero to $z^2$. The parity character and every pairing at zero equal one, so $u^2+v^2=2$. It follows that $(u-v)^2=0$. In both cases $u=b$.

For each class, apply admissible Schur to $F_c^{-1}E_c$ to obtain $E_c=z(c)F_c$. In the test of power $n$, linearity in the operator extracts $z(c)^n$ and the common factor cancels. Equality of the positive powers on a class forces $z(c)^n=1$ by evaluation on a nonzero vector, since $F_c^n$ is injective. This gives the required norm bound. The alternative square test gives the second scalar identity directly. Substituting the recovered scalar gives equality on the original inducing space.
