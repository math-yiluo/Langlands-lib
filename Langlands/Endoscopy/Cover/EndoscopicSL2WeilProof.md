# Evaluating the two relative cochains

`Langlands.Endoscopy.Cover.EndoscopicSL2.weil` proves `WeilStatement`.
The [statement](EndoscopicSL2Weil.md) gives the conventions of
Langlands–Shelstad, *On the definition of transfer factors*, §§2.5–2.6,
Lemma 2.5.A and the embedding, and Kaletha, *Covers of reductive groups
and functoriality*, §4.5, proof of Proposition 4.5.1 through (4.5.1).

The crossed product law gives $j^2=u$. The stabilizer of either root
is the even subgroup and the stabilizer of the pair is the whole group.
For $w=a j^i$ the unique member of $\{1,j\}$ in the right coset of $w$
is $j^i$. These facts verify the transversal and orbit conditions and
compute both `cosetCocycle` values in the definition of `chiCochain`.
The outer one is $w$, the inner one is the image of $a$. The gauge
compares with itself, so its sign product is empty. The single tensor
point at $2$ evaluated on $1$ gives $\chi(a)^2$.

On even elements the two characters are $\chi$ and $\chi^{-1}$.
Conjugation by an odd element interchanges them by `IsChi.conjugate`.
For an odd element $w$ the square has coordinate $a\bar a u$, so
$\chi(w^2)=\chi(u)=-1$ by the nonnorm hypothesis. This proves the
symmetric condition. In the squared cochain the sign disappears, giving
the inversion cocycle law by the four parity cases. For the auxiliary
cochain, surjectivity of the projection gives index two. Expanding its
two coordinates in the same four cases verifies the swap cocycle law.
Finally `IsChi.parameter` identifies $\chi(y)^2$ with
$\chi(y/\bar y)$, and inversion of the product gives `thirdTwo_eq`.
