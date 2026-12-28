# Common multiplicative coordinates at full places

Arthur, *A stable trace formula III*, §7, Lemma 7.2(iv), p. 98, and
§8, Lemma 8.1, pp. 118–124, identify the distinguished local data in
the approximation argument. `FullCompletionStatement` gives the
representation-theoretic consequence of compatible field identifications
used to compare the local maps in (8.7).

For a Galois extension of number fields $E/F$, `FullCompletion F E`
specifies a finite place $v$ of $F$ with a unique place $w$ above it.
Thus restriction gives an isomorphism
$\operatorname{Gal}(E_w/F_v)\simeq\operatorname{Gal}(E/F)$.
For two such places $P,Q$, `P.Compatible Q f` requires an isomorphism
$f:E_{w_P}\simeq E_{w_Q}$ to lie over an isomorphism of the lower
fields over the same rational $p$-adic field. Conjugation by the square
must respect the two restriction maps to $\operatorname{Gal}(E/F)$.

The result supplies a single integral Galois module $M$ and an
equivariant identification $p$ of its restriction at $P$ with
$E_{w_P}^{\times}$ in additive notation. For every compatible $Q,f$,
there is an equivariant identification $q$ at $Q$ satisfying
$q(x)=f(p(x))$ for every $x\in M$. Adjoining the coordinates via
`FullCompletion.place` gives `FullPlace.Matches` for the two places.
The same $M,p$ work simultaneously for all the other places. The
existence of the places and the compatible field squares is assumed.
