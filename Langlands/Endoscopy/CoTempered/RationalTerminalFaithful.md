# The signed terminal model from faithfulness

This is an internal construction for the index-two comparison of the
co-tempered intertwining operators in AGIKMS §6.5. It uses
`RationalTerminalModel` for the signed terminal functor and
`RationalAubertActionExact` for the connected finite-length action.

Fix matching connected and signed data at rank $t$. Suppose the restriction
of $A$ has finite length and the prescribed rank. Identify the full terminal
image in degree $|\Delta|-t$ with $X$ by $e$. For an additive complex-linear
induction functor on the chosen Levi subcategory, an endomorphism $B$ of $X$
and a bijective endomorphism $R$ of $A$, `Matches.faithfulOperatorModel`
constructs the `AubertModel` from this identification. The proof of
`faithfulOperatorModel_fullEndomorphisms` uses naturality of `Matches.operator`
for all endomorphisms. `faithfulTerminalComparison` uses the same naturality,
and its comparison sends every vector to its image under $e$.

The connected action is faithful by `RationalRealization.aubertAction_faithful`.
This follows from preservation of finite-length short exact sequences and of
irreducibles under the transported functor. When a natural square isomorphism
is supplied, `faithfulOperatorModel_eq` and `faithfulTerminalComparison_eq`
identify the constructions with `operatorModel` and `terminalComparison` by
proof irrelevance. The constructors themselves have no square hypothesis.
