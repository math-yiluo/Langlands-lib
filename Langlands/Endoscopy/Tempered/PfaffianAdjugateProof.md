# Multiplication by the skew trace gradient

`Langlands.Endoscopy.Tempered.pfaffianAdjugate` proves
`PfaffianAdjugateStatement`. Write $P$ for the full paired alternating sum
and $E=E_{ji}$ for a matrix unit. Express $tE$ as a column times a row.
The rank one determinant lemma gives
$\det(I+tE)=1+t\delta_{ij}$. By `pfaffianSum_laws`,
$$
P((I+tE)^t A(I+tE))=(1+t\delta_{ij})P(A).
$$
Expanding the matrix inside $P$ gives constant term $A$, linear coefficient
$E^t A+AE$ and quadratic coefficient $E^t AE$. Thus the derivative at zero
of this matrix curve equals the skew matrix $E^t A+AE$. Apply the chain
rule and the hypothesis on the trace pairing. Uniqueness of the derivative
gives
$$
\operatorname{tr}(H(E^t A+AE))=\delta_{ij}P(A).
$$
Transposing the first trace term and using skewness of both $A$ and $H$
gives $\operatorname{tr}(AEH)$. Cyclicity makes the left side equal to
$2\operatorname{tr}(HAE)=2(HA)_{ij}$. This proves the desired identity for
$HA$ entry by entry. Transposing it gives the result for $AH$.
