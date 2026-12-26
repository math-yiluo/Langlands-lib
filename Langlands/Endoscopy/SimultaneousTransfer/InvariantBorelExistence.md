# Invariant regular cocharacters of automorphisms preserving a Borel pair

This module states one proposition and proves nothing: `InvariantBorelExistenceStatement`. Over an algebraically closed field, an automorphism of a connected reductive group that preserves a Borel pair $(B, T)$ fixes a cocharacter of $T$ that is regular and dominant for $B$.

The module imports `Langlands.Endoscopy.SimultaneousTransfer.InvariantBorel`, which defines the structure `InvariantBorelDirection a b t` used in the conclusion.

## The statement

`InvariantBorelExistenceStatement` has these hypotheses:

- $K$ is an algebraically closed field (`[IsAlgClosed K]`), of any characteristic;
- $G$ is a connected reductive group over $K$ (`IsConnectedReductive G`);
- $b : B \to G$ and $t : T \to G$ form a Borel pair (`IsBorelPair b t`): $b$ is a Borel subgroup, $t$ is a maximal torus, and $t$ factors through $b$; here $T$ is a commutative group scheme;
- $a : G \cong G$ is an automorphism of group schemes over $K$ that preserves both members of the pair: $a \circ b = b \circ e$ for an automorphism $e$ of $B$ (`b ≫ a.hom = e.hom ≫ b`), and $a \circ t = t \circ d$ for an automorphism $d$ of $T$ (`t ≫ a.hom = d.hom ≫ t`).

The conclusion is that `InvariantBorelDirection a b t` is inhabited: there is a cocharacter $\lambda : \mathbb{G}_m \to G$ with $a \circ \lambda = \lambda$ (`cochar ≫ a.hom = cochar`) whose dynamic parabolic `Dynamic.parabolic λ` is represented by $b$ and whose dynamic centralizer `Dynamic.centralizer λ` is represented by $t$. In other words, $P_G(\lambda) = B$ and $Z_G(\lambda) = T$. Since the image of $\lambda$ lies in its own centralizer $Z_G(\lambda) = T$, the cocharacter $\lambda$ factors through $T$, and it is regular and dominant with respect to $B$.

No finiteness condition is imposed on $a$: it need not have finite order, and no power of it need be inner.

## Relation to `InvariantBorelDirection.exists_of_inner_power`

The module `Langlands.Endoscopy.SimultaneousTransfer.InvariantBorel` proves `InvariantBorelDirection.exists_of_inner_power`, which has the same hypotheses together with one more: some positive power $a^k$ is conjugation by a rational point of $G$. The statement here omits that hypothesis, and that theorem is its special case. Automorphisms with no inner power occur: for a torus $G = T = \mathbb{G}_m^2$ with the Borel pair $(T, T)$, the automorphism $(x, y) \mapsto (x y, y)$ has infinite order and no power of it is inner, since every inner automorphism of a torus is the identity.

## Sources

Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math. Jussieu 3 (2004), Lemma II.1.1 (printed p. 483, PDF p. 12), concerns an element $\delta$ of a twisted space whose automorphism $\mathrm{Ad}(\delta)$ preserves a Borel pair $(B, T)$. Its proof begins: since $\delta$ preserves the positive Weyl chamber defined by $B$, there is a strongly regular semisimple element of $T$ fixed by $\delta$ whose centralizer in $G$ is $T$. The statement here is the analogue of that step with a cocharacter of $T$ in place of an element of $T$. Labesse's proof of Proposition III.3.4 (printed p. 501, PDF p. 30), the existence of prenorms for quasi-semisimple elements, applies Lemma II.1.1.

Labesse says that Lemma II.1.1 is part of Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), Theorem 1.1.A (printed p. 13, PDF p. 18), whose proof they leave to Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968). Kottwitz and Shelstad work over a field of characteristic zero. In the proof of his Theorem 8.2 (printed pp. 52–53, PDF pp. 54–55), on the connectedness of the fixed points of an automorphism of a simply connected semisimple group, Steinberg observes that an automorphism fixing a Borel subgroup $B$ and a maximal torus $T$ of $B$ acts on the roots of $T$ and permutes the positive ones; that observation is the starting point of the proof sketch below.

## Proof sketch

Since $a$ preserves $T$ and $B$, it acts on the cocharacter group $X_*(T)$ and the character group $X^*(T)$, compatibly with the pairing, and permutes the roots of $T$ in $B$, which are the positive roots. It therefore permutes the positive coroots, and the sum $\lambda$ of the positive coroots is fixed by $a$. The cocharacter $\lambda$ pairs to $2$ with every simple root, so it is regular and dominant: $P_G(\lambda) = B$ and $Z_G(\lambda) = T$. When $G$ is a torus there are no roots, $B = T = G$, and $\lambda$ is the trivial cocharacter. This module contains only the statement.
