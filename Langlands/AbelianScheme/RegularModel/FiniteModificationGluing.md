# Gluing a finite morphism along two open charts

Suppose \(Z=U\cup V\) with \(U,V\) open and a finite morphism
\(T\to U\) that is an isomorphism over \(U\cap V\).
Glue \(T\) to \(V\) along the copy of the overlap, using the pushout
of the two open immersions. The Cartesian squares on each chart
identify the restrictions of the induced morphism to \(Z\) with
\(T\to U\) and the identity on \(V\). Finiteness is local on \(Z\),
so the induced morphism is finite.

A morphism \(X\to Z\) with a given lift to \(T\) over \(U\) then lifts
to the glued scheme. On the overlap, the two local lifts agree by
the Cartesian square over \(V\). The pullback square for the lifted
morphism over the chart \(V\) identifies its restriction there with
the original morphism over \(V\).

The construction applies to the finite part of an affine Stein
factorization. On a base change where the original morphism is an
isomorphism, the proper surjective first map is a monomorphism and hence
a closed immersion. If the intermediate scheme is reduced, the first
map is then an isomorphism, and the finite part is an isomorphism on
that base change. These arguments use the open gluing and proper
quasi-finite criteria in the Stacks Project.
[Gluing schemes](https://stacks.math.columbia.edu/tag/01JA)
