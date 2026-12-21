# Transport of geometric points and finite cocharacters under scalar extension

`ScalarTorusCup.ofIso` constructs the comparison data for restriction of the torus cup pairing. This is a consequence of the functoriality of scheme points and the Galois action on the cocharacter lattice.

Let $F\subset E\subset P$ be a tower of fields with $P$ Galois over both bases. Let $K$ and $L$ be extensions of $P$, with compatible algebra structures over the lower fields as in the Lean signature. Fix an $F$-isomorphism $j:K\to L$ carrying the chosen embedding of $P$ in $K$ to that in $L$. Given commutative group schemes $T/F$ and $U/E$, assume $T_P$ is a split torus and fix $i:T_E\simeq U$.

## Points

For the point calculation it suffices to have a group scheme map $M_E\to N$. The map `ScalarPoints.transport` first applies $j$ to the coefficients, then uses the pullback equivalence $M(L)\simeq M_E(L)$ and postcomposes by the given morphism. For $\sigma\in\operatorname{Aut}_E(L)$ the restriction map used here sends $\sigma$ to $j^{-1}\sigma j$. Its action on $P$ is the restriction of $\sigma$ to $P$ regarded as an $F$-automorphism. Naturality of the pullback equivalence shows that the point map intertwines these actions. The same naturality and the compatibility of $j$ with the two embeddings of $P$ identify transport of an extended $P$-point with extension of the corresponding $P$-point of $N$.

## Cocharacters and evaluation

`ScalarTorusCup.factor` is the composite $T_P\simeq (T_E)_P\xrightarrow{i_P} U_P$. Postcomposition gives an integral lattice isomorphism. Equivariance for $\operatorname{Gal}(P/E)$ follows first from `cocharacterLattice.galoisRepresentation_scalarExtension` for the tower isomorphism and then from naturality of transport for the morphism $i$.

To check evaluation, the inverse tower isomorphism followed by projection to $T$ is the composite of the two projections to $T_E$ and $T$. Cancelling the inverse gives the comparison on $P$-points in the forward direction. Naturality of `baseChangeCoeffEquiv` then identifies the point map for the composite with change of ground field followed by $i$. Evaluating a cocharacter on a unit is composition of the corresponding scheme maps. Associativity thus gives `factor_evaluation` for each pure tensor of a unit and a cocharacter. Extension from $P$ to the two coefficient fields gives the final compatibility required by `ScalarTorusCup`.

The comparison still requires the indicated isomorphism and compatible field embeddings. Applying `ScalarTorusCup.value` also requires its hypotheses on the class and the characters.
