# The norm obstruction of a symmetric Gram parameter

Let \(F/E\) be a quadratic extension of number fields and \(A\) a central simple
\(F\)-algebra with an involution \(\tau\) of the second kind (`FirstKindInvolution E A`
acting on \(F\) by the nontrivial automorphism of \(F/E\)). Let \(L\subseteq A\) be a
maximal subfield containing \(F\) (an \(F\)-algebra map \(\varepsilon : L\to A\) with
\(\dim_F A=(\dim_F L)^2\)), and suppose \(L=F\otimes_E K\) for a field \(K\) of finite
degree over \(E\) (an isomorphism \(e\) restricting to an embedding \(\iota : K\to L\)).
Let \(\mathbb A_E\) be the adèle ring of \(E\).

`adelicGramFixedFieldUnit ε ι` is the map
\((\mathbb A_E\otimes_E K)^\times\to(\mathbb A_E\otimes_E A)^\times\) induced by
\(\varepsilon\circ\iota\).

## The obstruction theorem

`ordinaryGram_quadraticIdeleNormObstruction_eq_one` takes a rational unit \(g\) with
\(\tau(g)=g\), an adelic unit \(b\) of \(K\) and an adelic unit \(x\) of \(A\) with the
adelic Gram equation
\[
(1\otimes g)\,\varepsilon\iota(b)=x\,\tau(x).
\]
It assumes a real place \(w\) of \(K\) whose restriction to \(E\) becomes complex in
\(F\). It concludes that the idèle of \(K\) given by \(b\) has trivial quadratic
obstruction for \(L/K\) (`quadraticIdeleNormObstruction K L`), so it is a principal idèle
times the idelic norm of an idèle of \(L\), by `quadraticIdeleNormObstruction_eq_one_iff`.

The proof has three steps.

1. The Library's `unitaryEmbeddingNormObstruction` applies the relative reduced norm to
   the Gram equation. It gives a rational \(d\in E^\times\), the reduced norm of \(g\), and
   an adelic unit \(z\) of \(F\otimes_E\mathbb A_E\) with
   \(N_{F/E}(z)=d\cdot N_{K/E}(b)\) for the determinant norms on the adelic tensors.
2. The private lemma `ordinaryIdeles_norm_relativeUnits_val` identifies the determinant
   norm on \(\mathbb A_E\otimes_E M\) with the idèle norm through
   `relativeIdeleBaseChangeMulEquiv` and `IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv`.
   Hence \(N_{K/E}(b)=d^{-1}N_{F/E}(c)\) as idèles of \(E\), where \(c\) is the idèle of
   \(F\) given by \(z\). So the norm of \(b\) to \(E\) has trivial obstruction for \(F/E\).
3. `quadraticIdeleNormObstruction_norm_eq_one_iff` uses the real place \(w\): an idèle of
   \(K\) has trivial obstruction for \(L/K\) exactly when its norm to \(E\) has trivial
   obstruction for \(F/E\).

## Source

This is the norm calculation behind the rational realization of the symmetric Gram
parameters of the unitary classes grouped in a stable class in Clozel,
*Représentations galoisiennes associées aux représentations automorphes autoduales de
\(\mathrm{GL}(n)\)*, Publ. Math. IHÉS 73 (1991), §4.2, formulas (4.4)–(4.5), printed p. 122.
Clozel counts these classes with Kottwitz's cohomological invariants. Here the obstruction is
made explicit by the reduced norm and the quadratic Artin map.
