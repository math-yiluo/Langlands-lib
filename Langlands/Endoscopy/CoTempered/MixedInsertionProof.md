# Proof of insertion below the removal threshold

`mixedInsertion` proves [`MixedInsertionStatement`](MixedInsertion.md). Fix the data of the statement: the larger irreducible $\pi$ with standard multisegment $m+R$, where $R$ is `removed ρ d k s`; the smaller irreducible $\pi'$ with multisegment $m$; the common tempered part $\tau$; and a `JacquetInsertion.Model` $M$. Write $x=(d-1)/2$. The hypothesis `Below ρ d m` says that every segment of $m$ on the line of $\rho$ starts strictly below $x$. The proof produces an injective intertwiner from $\pi$ to $M.Y_0$.

The argument is that of `jacquetInsertion` in [`JacquetInsertionProof`](JacquetInsertionProof.md), with one change in the ordering step. There the retained segments on the line of $\rho$ come from $m$ alone, and the doubled translates lie on another line. Here no doubled translates are adjoined, and `Below` is applied to all of $m$ directly.

## A surjection from an unsorted induction onto a simple subobject

`M.socle` gives an irreducible $z$ and a nonzero intertwiner $i:z\to Y_s$. It is injective because a nonzero intertwiner out of an irreducible representation is injective (`Representation.IsIrreducible.injective_or_eq_zero`). Its transpose on smooth contragredients is surjective by `contragredientMap_surjective_of_injective_of_compact_cofinal`, since compact open subgroups are cofinal in the local group. Pulling it back along the automorphism $\theta$ of $M$ (`pullbackMap`) does not change the underlying map. So it gives a surjection from the twisted dual of $Y_s$ onto the twisted dual of $z$.

From the standard module of $\pi'$ take the ordered induction $P$ of $m$ and the surjection $q$ onto $\pi'$. `M.induce` turns them into a surjection from $C(\mathtt{front}\mathbin{+\!\!+}P)$ onto the twisted dual of $Y_s$. Here $\mathtt{front}$ is `JacquetInsertion.front ρ d k s`, a list enumerating $R$. Composing with the transpose above and with the equivalence `M.fixed z` between the twisted dual of $z$ and $z$ gives a surjection from $C(\mathtt{front}\mathbin{+\!\!+}P)$ onto $z$.

## Ordering the inserted segments

Let $\mathrm{Onto}(l)$ be the property that $C(l)$ maps onto $z$. Composing with the equivalences of `M.swap` in either direction shows that $\mathrm{Onto}$ is preserved by every exchange allowed by `Line.CanSwap`. So the property satisfies `Line.Exchanges` on the line of $\rho$.

`NegativePacking.Line.order` is applied with $w=\mathtt{front}$ and $t$ the list of $P$. Here $t$ is ordered by `ordered_iff`, since $P$ is antitone by midpoint. Every segment of $\mathtt{front}$ lies on the line of $\rho$ and starts at $x$, by the private lemma `front_lo`, which uses `front_eq` and `endpoints`. The enumeration `P.enum` of the smaller standard module and `Fin.univ_val_map` show that the multiset of $t$ is $m$. So, by `Below`, every segment of $t$ on the line of $\rho$ starts strictly below $x$. Segments of $m$ on other lines need no condition. The result is an ordered list $l$ with $\mathrm{Onto}(l)$ and the multiset of $\mathtt{front}\mathbin{+\!\!+}t$. By `front_eq` this multiset is $R+m$, which is $m+R$ by commutativity of multiset addition.

## Identification with the head and descent to $Y_0$

The standard module of $\pi$ provides an ordered induction $L$ of $m+R$ and its head map. `M.standard` gives an equivalence $C(l)\cong L$, so $L$ also maps onto $z$. Under `HasHead`, the kernel of every surjection from $L$ onto an irreducible equals the kernel of the head map onto $\pi$. Then the map onto $z$ descends to a surjective intertwiner $\pi\to z$ (`LinearMap.liftOfSurjective`). This intertwiner is nonzero, hence bijective because $\pi$ and $z$ are irreducible. Consequently $\pi$ and $z$ define the same irreducible class. This is the private lemma `head_eq`, which concludes with `irreducibleIsoClass_eq_of_equiv`.

Thus $i$ is an injection $\pi\to Y_s$. The private lemma `down` composes it with the injections $Y_{i+1}\to Y_i$ of `M.step` for $i<s$ to obtain an injection into $Y_0$. When $s=0$ it returns $i$ itself.

The private lemmas `front_eq`, `front_lo`, `head_eq` and `down` of this file repeat those of the same names in `JacquetInsertionProof`, where they are private as well.

## Source

The argument follows the insertion step in case (c) of §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 132–137. The reordering uses the argument of Proposition C.5.1, pp. 177–178. In the Lean proof every representation-theoretic input comes from the hypotheses packaged in `JacquetInsertion.Model` and from the two standard-module hypotheses of the statement.
