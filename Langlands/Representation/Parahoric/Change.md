# Changing a compatible decomposition

`Langlands.Parahoric.Pair.Compatible` is the four intersection condition of
Crisp–Meir–Onn, arXiv:1607.04486v1, Theorem 2.15(4), p. 10. For example,
`Factors U U' V'` means $U=(U\cap U')(U\cap V')$. The inclusion into $U$
is automatic, and taking inverses gives the opposite order. For two pairs with
the same Levi homomorphism, `changeRes` and `changeInd` give the natural
isomorphisms of restriction and induction on smooth complex representations
of profinite groups. Only normalization, continuity and the four factorizations
are needed here, so in particular this applies to the virtual decompositions of
the theorem and to actual Iwahori decompositions.

Write $P,Q,P',Q'$ for the respective averages over $U,V,U',V'$.
`changeMap` sends $x$ in the image of $PQ$ to $P'x$. Two applications of
`avg_insert` give $P'PQ=P'PQ'Q=P'Q'Q$, which proves membership in the
new image. Similarly $QP'P=QP$, so if $P'x=0$ then $Qx=0$. Injectivity
of $Q$ on the image of $PQ$ gives $x=0$. On finite-dimensional inputs, the
injective maps in both directions have bijective composite. Naturality and
local finiteness then give surjectivity on all smooth inputs.

`changeInd` uses uniqueness of right adjoints with the restriction comparison
in the reverse direction. Evaluating the adjunction on the counit gives
`changeInd_apply`. In the right-translation model the new value at $g$ is the
average of $f(v'g)$ over $v'\in V'$. This is the function-model counterpart
of right convolution with the opposite idempotent in Dat,
arXiv:math/0607405v1, Lemme 2.8, p. 7, with inversion exchanging the translation
conventions. The argument uses complex coefficients throughout.
