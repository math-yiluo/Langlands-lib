# The weak Jacquet coefficient along a semistandard contracting point

The split component of a chosen semistandard Levi model acts centrally
on the literal Levi by `literalSplitComponentHom`. For a tempered
representation, a generalized exponent of this action on the ordinary
normalized Jacquet module has norm one at the contracting cocharacter
point exactly when it is unitary on the split component.

The proof transports the literal Jacquet action to the represented
parabolic, which has the same radical and Levi point subgroups. The
represented exponent lies in the nonnegative root cone by temperedness.
The cocharacter that presents the parabolic also presents its radical,
so `norm_cocharacterPoints_eq_one_iff_isUnitary_of_mem_nonnegCone`
gives the norm criterion. Applying the weak projection comparison to
the coefficient of any vector and linear functional gives
`weakPart_zpowersHom_eq_literalJacquet_of_tempered` when the Jacquet
module is admissible.

This is the coefficient comparison underlying the weak term in
Waldspurger, Lemma III.5.1, with the exponent selection of III.2–III.3.
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
