# Character projectors and traces of normalizing automorphisms

`Langlands.FiniteCharacter.CharacterTraceStatement` isolates the finite group
calculation in Ngô §8.1.5–6 and the finite extension formula following
Proposition 8.1.13. Let $G$ be a finite group, $K$ a field of characteristic
zero, $V$ a finite-dimensional $K$-vector space, $\rho$ a representation and
$\chi:G\to K^\times$ a character. The simultaneous eigenspace
`space ρ χ` is `Langlands.LieKolchin.weightSpace` for the underlying
scalar-valued function. Its vectors satisfy $\rho(g)v=\chi(g)v$ for every $g$.
The first assertion says `projector ρ χ`, given by

$$
 e_\chi=\frac{1}{|G|}\sum_{g\in G}\chi(g)\rho(g^{-1}),
$$

maps into this space and acts there by the identity.

Let $\sigma$ be a group automorphism preserving $\chi$, and $F$ a linear
automorphism with $F\rho(g)=\rho(\sigma g)F$. The construction `restrict`
acts by $F$ on the simultaneous eigenspace, with inverse induced by $F^{-1}$.
For the forward map it writes each group element as $\sigma g$ and applies
the intertwining identity. For the inverse it applies $F$ to the desired
equality. Both arguments use $\chi(\sigma g)=\chi(g)$. The second assertion
is that for every natural number $n$, including zero,

$$
 \operatorname{tr}((F|_{V_\chi})^n)=
 \frac{1}{|G|}\sum_{g\in G}\chi(g)\operatorname{tr}(F^n\rho(g^{-1})).
$$

The statement allows $\sigma$ to act nontrivially on $G$. When $G$ is the
commutative geometric component group, the intended action $\rho(g)$ is
pullback by $g$ and $F$ acts by geometric Frobenius. Inversion occurs on
the operator in the sum. The construction of `restrict` applies only to
invariant characters. The geometric identification of these traces with
fixed-point counts lies outside this linear result.

## Sources and derivation

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
  **111** (2010), pp. 137–138, §§8.1.5–6, and p. 140 following Proposition
  8.1.13, `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Laumon–Ngô, *Le lemme fondamental pour les groupes unitaires*, Annals of
  Mathematics **168** (2008), pp. 569–571, Appendix A.3, especially Lemma
  A.3.2(i) and its proof, `laumon-ngo-2008-unitary-published`, SHA-256
  `b14685da6398b182796dfe6174ff2267e52a8ee3743a380dbc35fabcf546268f`.

The appendix works with a proper scheme and a smooth commutative group of
finite type with split components. Its character average in each degree
extends algebraically to the normalizing situation by reindexing the group
sum, restricting $F$ to the stable eigenspace and cycling the trace through
the projection. This derivation needs neither commutativity of $G$ nor a
splitting field for all its representations. This module states the projector
and trace assertions.
