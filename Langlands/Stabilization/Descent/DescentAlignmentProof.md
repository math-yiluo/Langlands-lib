# Proof of the real isomorphism criterion

`descentAlignment` proves `DescentAlignmentStatement`. The proof computes
the image and kernel of the two projections in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.6.10, pp. 722–724.
It works directly with the projections: no dimension count is used.

## The kernel of the two projections

Write $P$ for the map on all of $E$ given by the two projections in
`descentPair`. On $M$ the first projection has kernel $R$, by taking the
orthogonal complement twice inside $M$. The second projection has kernel
$L$ on $E$. Thus on $M$ the pair has kernel $R\cap L$.

## The bijectivity criterion

Assume the restriction to $A\cap G^\perp$ is bijective. By injectivity the
orthogonal complement of $G$ in $A\cap R\cap L$ is zero, so the intersection
is $G$. For $x\in M$ lift $P(x)$ by surjectivity. Subtracting the lift from
$x$ leaves an element of $R\cap L$, proving $M=A+(R\cap L)$. For arbitrary
$x\in E$ lift the pair with first component zero and second component that
of $P(x)$. The lift belongs to $R$ and the difference belongs to $L$, so
$R+L=E$.

Conversely the intersection equality gives injectivity, since the kernel of
the restriction lies in $A\cap R\cap L\cap G^\perp=G\cap G^\perp=0$. Given a
pair $(b,c)$ in the target, decompose $c-b=r+l$ using $R+L=E$. The vector
$b+r=c-l$ belongs to $M$ and maps to $(b,c)$. Remove a summand in
$R\cap L$ to move it into $A$, using $M=A+(R\cap L)$, then remove a summand
in $G$ to move it into $A\cap G^\perp$. Both operations preserve the image,
because $G\le R\cap L$ and $P$ vanishes on $R\cap L$.

## The two complementarity conditions

The theorem `Alignment.complementary` states that for subspaces $A,R,M$ of
$E$ containing $G$, `DescentComplementary G M A R` holds exactly when
$A\cap R=G$ and $A+R=M$. For a subspace $X\ge G$ write
$X=G\oplus(X\cap G^\perp)$. The slices $A\cap G^\perp$ and $R\cap G^\perp$
sum to $(A+R)\cap G^\perp$, by the modular law. They intersect in
$(A\cap R)\cap G^\perp$, which is zero exactly when $A\cap R=G$. The sum
equals $M\cap G^\perp$ exactly when $A+R=M$.

For $G\le Z\le R\cap L$ this turns `DescentComplementary G M A Z` into
$A\cap Z=G$ and $A+Z=M$, and `DescentComplementary Z ⊤ R L` into
$R\cap L=Z$ and $R+L=E$. The equality $R\cap L=Z$ forces $Z=R\cap L$. After
this substitution the four equalities are the three conditions of the
criterion, which hold exactly when the map is bijective. Conversely those
three conditions together with $Z=R\cap L$ give all four equalities.
