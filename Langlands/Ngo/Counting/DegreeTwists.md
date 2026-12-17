# Twisted points over varying extensions

Let \(G\) be a commutative group scheme acting on \(X\) over the finite
field \(k\). Write \(\sigma\) and \(\tau\) for geometric Frobenius on
\(P=G(\bar k)\) and \(M=X(\bar k)\) respectively. Following Ngô, *Le
lemme fondamental pour les algèbres de Lie*, §§8.1.11–14, pp. 139–141,
`DegreeTwists k G a n` is the groupoid with objects
\[
 (x,p)\in M\times P,\qquad p\cdot\tau^n x=x.
\]
An arrow labelled by \(h\in P\) carries this object to
\((h\cdot x,hp(\sigma^n h)^{-1})\). The lemma `degreeAction` proves
compatibility of the two powers with the action by induction, applying
the one-step compatibility at each successor.

For \(G\) locally of finite type, let \(c\) be the projection onto its
geometric component group. Given a character \(\chi:P\to K^\times\)
invariant under \(\sigma\) and a proof of finiteness of this groupoid,
`degreeMass` is the following element of the field \(K\).
\[
 \#(\ker c)^{\sigma^n}
 \sum_{[(x,p)]}\frac{\chi(p)}{\#\operatorname{Aut}(x,p)}.
\]
In the counting formula \(n>0\), \(K\) has characteristic zero, and
the fixed kernel is finite. The definition uses `Nat.card` and division
in \(K\). It keeps \(\chi\) fixed and deduces its invariance under each
power by induction. In particular passing to a finite extension does
not require choosing a new lift of a character.

`DegreeTwistsStatement` relates this presentation to extension of scalars
when \(G\) and \(X\) are locally of finite type. For a finite extension
\(E/k\) of degree \(n\), take the pullbacks \(G_E,X_E\). The statement
gives an isomorphism \(\bar E\simeq\bar k\) over \(k\) and the action
on \(X_E\) obtained by pulling back the action morphism, using the product
comparison of the pullback functor. Composing points with the induced
map on spectra and the projection to the original scheme gives a group
isomorphism \(f\) on geometric group points and a bijection \(r\) on
geometric space points. They intertwine the actions and send geometric
Frobenius over \(E\) to \(\sigma^n,\tau^n\). Quasi-compactness of the
geometric stabilizers passes to the new action.

The conclusion is an equivalence from `SchemeTwists` over \(E\) to
`DegreeTwists` over \(k\), acting by \((r,f)\) on objects and \(f\) on
arrow labels. The comparison comes from the universal property of
pullback, including for the stabilizer fibre, and the identity
\(\#E=(\#k)^n\). The explicit labels allow the section cocycle description
in `QuotientTwistsStatement` to be used over \(E\) with the character
\(\chi\circ f\).
