# The regular Weyl covering as a torsor of schemes

`Langlands.Ngo.ToralRegularTorsorStatement` states the split regular covering
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.1, printed pp. 8–9,
and the étale assertion over the complement in §1.10, Lemma 1.10.1, p. 20.
Assume a finite reduced based root datum on full finite free lattices and a
field `k` satisfying `GoodCharacteristic k b`.

Write $p:U\to V$ for `toralRegularCover k P`, the actual restriction of the
quotient to the discriminant complement. The proposition says that $W$ is
finite, $p$ is finite, étale and surjective, and the maps `toralRegularGraph`

$$
U\longrightarrow U\times_V U,\qquad x\longmapsto(w x,x)\qquad (w\in W)
$$

exhibit the self-pullback as a coproduct of copies of $U$ in schemes. Lean
expresses the last condition by the existence of a colimit structure on the
specified cofan. This is the torsor comparison for the split constant group,
whose product with $U$ over $V$ is the disjoint union indexed by $W$. The
translation maps use the left action from `Langlands.Ngo.ToralWeylAction`.
