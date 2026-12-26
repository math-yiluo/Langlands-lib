# The last skew block gives a line of unit slope

`Langlands.Endoscopy.Tempered.pfaffianLine` proves `PfaffianLineStatement`.
Write $P$ for `pfaffianSum e`. Let $g$ be the matrix given by
`skewPairs` and put $B=g^t A g$.
Write $r,s$ for the coordinates of the remaining pair. Put
$Z=E_{rs}-E_{sr}$ and $M=(m+1)!\,2^{m+1}$. By `pfaffianBlocks`,
$$
P(B+dZ)=M(B_{rs}+d).
$$
In fact the first $m$ upper entries stay equal to one, and only the last
upper entry changes.

Set $Y_0=(g^{-1})^t Z g^{-1}$. It is skew and $g^tY_0g=Z$.
By `pfaffianSum_laws`, the left hand side equals
$\det(g)P(A+dY_0)$. Since $M$ and $\det g$ are nonzero, taking
$Y=(\det(g)/M)Y_0$ and subtracting the value at $d=0$ gives the asserted
identity for $P(A+tY)$.
