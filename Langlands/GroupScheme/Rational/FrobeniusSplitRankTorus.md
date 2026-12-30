# Arithmetic Frobenius and the torus quotient

The lemma `FrobeniusSplitRank.dense_rank` treats a smooth connected solvable
affine group $D$ over a finite field $k$. Put $q=|k|$, $p=\operatorname{char}k$
and let $K$ be an algebraic closure of $k$. Assume the hypotheses on $H$ and
$\pi$ from `FrobeniusSplitRankStatement`, with $H$ now a Zariski dense subgroup
of $D_K(K)$. Write $\phi$ for arithmetic Frobenius.

## Characters

For a geometric character $\chi$ of $D$, write $\psi=\phi\chi$ for its Galois
translate. Given $x\in H$, put $y=\phi x$. The element $y/x^q$ belongs to the
kernel of $\pi$, so it has $p$-power order. Its image under $\psi$ is trivial
by injectivity of iterated Frobenius. Galois equivariance of evaluation gives
$$
   \psi(x)^q=\psi(y)=\phi(\chi(x))=\chi(x)^q.
$$
Cancel Frobenius. This proves equality of the two characters on $H$. To pass
to equality of morphisms, `character_ext` uses the dense union of the ranges
of the points in $H$, reducedness of the source and separatedness of the
multiplicative group. This proves `characters_fixed`.

For a torus $Q/k$, `split_of_fixed` shows that fixation of all geometric
characters by $\phi$ implies splitting over $k$. Choose a finite Galois
splitting field $L$ and embed it in $K$. Extension to $K$ is injective on the
character lattice over $L$ because $Q_L$ is split. The tower comparison
`towerCharacterOf_transport` intertwines the two Frobenius actions since the
embedding respects $q$-th powers. Hence Frobenius fixes the lattice over $L$.
Its powers exhaust $\operatorname{Gal}(L/k)$, so
`IsSplitTorus.of_galoisFixedCharacters` applies.

## Comparison of ranks

The unipotent radical $U$ of $D$ is geometric since $k$ is perfect. The
solvable group quotient theorem gives an fppf quotient $D\to Q$ by $U$, with
$Q$ a torus. After extension to $K$ this morphism is flat and surjective,
hence an epimorphism of schemes. Its pullback on characters is therefore
injective and commutes with the Galois action. By the character argument,
$Q$ splits over $k$. Choose a split presentation with index set $J$.

Compose $H\to Q_K(K)$ with the resulting identification with $(K^\times)^J$
to obtain $f$. Every element of $\ker\pi$ has $p$-power order, so $f$ kills
it. Conversely an element of $\ker f$ lifts to $U_K(K)$ by the description of
the kernel of the base changed quotient. It has $p$-power order by unipotence
and is killed by $\pi$. Thus `card_le` gives $|I|\le |J|$. The split
presentation gives $|J|\le\operatorname{splitRank} Q$ and
`splitRank_eq_of_perfect_field_unipotent_quotient` identifies this rank
with $\operatorname{splitRank} D$.
