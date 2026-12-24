# Parahoric induction as a left adjoint

For the closed product condition `Pair.IsProduct` on profinite groups,
`Pair.leftAdj` gives $I\dashv R$ on smooth complex representations.
Together with `Pair.rightAdj` this proves the two adjunctions in Dat,
Corollary 2.9(i), and Crisp–Meir–Onn, Theorem 2.15(2–3), in the actual
product case. The unit of $I\dashv R$ is exactly the inverse of the
counit of $R\dashv I$, so it is a natural isomorphism. The counit
$I R N\to N$ splits the unit $N\to I R N$ of the other adjunction.

The argument uses semisimplicity and the product isomorphism. Any map $a$
of smooth representations has a generalized inverse $b$ satisfying
$a b a=a$, by lifting the identity of the image to the domain and
extending the lift to the codomain. Restriction detects equality of maps
$f,g:I M\to N$. Indeed, if $R f=R g$, compose with a generalized inverse
$b$ of $f-g$. Then $b f=b g$ by the Hom equivalence of $R\dashv I$,
since their common target is induced. Consequently
$f-g=(f-g)b(f-g)=0$.

Write $e:R I\cong\mathrm{id}$ for `resIndIso` and $u$ for the unit of
$R\dashv I$. The triangle identity gives $R(u_N)=e_{R N}^{-1}$. Thus any
generalized inverse $s_N$ of $u_N$ satisfies $R(s_N)=e_{R N}$. This
characterizes $s_N$ uniquely by the detection result, and naturality
follows by applying restriction. The new unit $e^{-1}$ and counit $s$
satisfy the triangle on $R$ immediately. For the triangle on $I$, apply
restriction and use naturality of $e$ and the inverse identity. The same
detection argument gives $u_N s_N=1$.
