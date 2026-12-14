# Computing the joint centralizer in regular coordinates

`virtualRegularAction` writes left multiplication as a ring map to the
endomorphisms of the given right vector space. The basis gives a matrix
algebra isomorphism, and applying the embedding entrywise gives an injection
$T$ from these endomorphisms to matrices over $R$. Right multiplication by
$t$ in $M$ becomes the scalar matrix with entry $ρ(t)$. This proves both the
center and commutation identities.

For the converse, a matrix commuting with the left action and the diagonal
generator commutes with the whole diagonal field. Indeed `polyLift` writes
any $j(t)$ as the image of a polynomial in $g$. When checking an entry,
its column index gives a nonzero basis vector, so $j$ is injective and this
polynomial represents $t$. The self-centralizer hypothesis now puts each
entry in the image of $ρ$, hence the matrix is $T(u)$ for an $M$-linear $u$.
Injectivity of $T$ gives $u(a)=a u(1)$ by commutation with left multiplication.
Linearity on the right shows that $u(1)$ commutes with $j(g)$. Another use of
`polyLift` puts $u(1)$ in $j(M)$, so $T(u)$ belongs to the diagonal field.
