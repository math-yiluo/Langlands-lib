# Second moment of the classical positive roots

For a finite set $P$ of vectors and a real linear functional $E$, `Cartan.rootMoment` is the vector
$$
 M_P(E)=\sum_{\beta\in P} E(\beta)\beta.
$$
This contraction of the second moment tensor is insensitive to the choice of a sign for each vector. For a `Frame` of rank $r=\lfloor N_O/2\rfloor$ with forms $f_i$, `Frame.moment` computes
$$
 M_P(E) = \big(4(N_O\bmod 2) + 2\max(r-1,0)\big)\sum_i E(f_i)f_i.
$$
`momentFactor_pos` proves strict positivity of the coefficient whenever a root index exists. This qualification accommodates the empty root system in rank one of the even case.

The computation is derived from the root list of `ProductRealFrame`. `Frame.long`, `Frame.plus` and `Frame.minus` recover the forms themselves by extensionality. Each $2f_j$ contributes four copies of $E(f_j)f_j$. For each $i<j$, adding the contributions from $f_j+f_i$ and $f_j-f_i$ cancels the mixed terms and contributes two copies for each of the two indices. `sum_pairs` counts the earlier and later indices separately using finite intervals. Finally the bijection from the indexed list to $P$ turns this calculation into the formula for the moment. No independence or metric assumption on the forms enters here.
