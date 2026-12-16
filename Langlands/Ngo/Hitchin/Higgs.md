# Higgs pairs and descent of the characteristic section

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §§4.2.1–4.2.3, pp. 57–58, describes a Higgs field by a map to a
quotient stack and gives the map to the base induced by the Chevalley
morphism. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The groupoids and pullbacks

For a group scheme $G$ over $Y$ acting on $V$ over $Y$, `HiggsPair G V`
consists of a left fppf torsor $E$ and an equivariant map $φ:E\to V$.
The arrows are equivariant isomorphisms preserving $φ$. They form a
groupoid since the field equation is preserved by composition and inversion.
`HiggsPair.pullbackFunctor` pulls back the torsor, the action, the field
and the arrows along a map to $Y$. It uses the induced action on the
pullback of $V$.

For schemes $X,S$ over $B$ and $G,V$ on $X$, `Higgs X G V S` takes these
pairs on $Y=S\times_B X$ with $G,V$ pulled back from $X$. `forgetField`
maps them to `Bun X G S`. In the application $V$ is the twisted Lie scheme
$\mathfrak g_D$ with the adjoint action. With the left action convention
an equivariant map satisfies $φ(gx)=gφ(x)$, or $φ(xg)=g^{-1}φ(x)$ for the
corresponding right torsor. This implements the quotient description in
§4.2.2. The twist and action are inputs to the construction.

## The characteristic section

`HiggsPair.Invariant G χ` requires the composites of $χ:V\to C$ with the
action and with the second projection to agree. The equation holds on
all test points and survives pullback since the monoidal comparison for
pullback preserves second projections.

On $Y$, any two points of $E$ over the same test object differ by a group
element. Equivariance and invariance therefore make $χφ$ agree on these
points. The fppf cover $E\to Y$ is an effective epimorphism, so
`exists_section_of_forall_eq` gives a section `HiggsPair.characteristic`.
Its pullback to $E$ is $χφ$. Cancelling the epimorphism proves equality on
isomorphic pairs and, after a pullback, the formula
`HiggsPair.characteristic_pullback` for the new section.

On the curve family apply this descent to the pullback of the invariant
map on $X$ and project the result to $C$. This gives
`characteristicParameter X χ h P`. `characteristicFunctor` sends the
whole fibre groupoid to the discrete groupoid of sections of $C$ over
$Y$. The construction gives the functor on each fibre and the pullback
formula on schemes. It does not prove stack descent or algebraicity.
