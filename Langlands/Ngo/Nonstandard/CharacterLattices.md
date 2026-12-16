# Two indices for a rational isogeny

Ngô, *Le lemme fondamental pour les algèbres de Lie*, published version, Definition 1.12.1, §1.12.5 and Lemma 1.12.6, pp. 23–25 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), gives the lattice condition used in the nonstandard fundamental lemma. Compare Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Definitions 17.1 and 17.4, p. 172 (`halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`). This module states three algebraic comparisons in `Langlands.Ngo.Nonstandard`.

## Character convention

Use `Langlands.Endoscopy.Nonstandard.Isogeny A B` and write $X_1=A.X$, $X_2=B.X$. Follow the arrow $\psi^*:X_{2,\mathbb Q}\to X_{1,\mathbb Q}$ of Definition 1.12.1 and the proof of Lemma 1.12.6. The arrow between rational character spaces in the paragraph on indices in §1.12.5 runs the other way. Taking its inverse and working in the first space gives the same two indices, since isomorphisms carry intersections to intersections.

`firstLattice` is $L_1=1\otimes X_1$ and `secondLattice` is $L_2=\psi^*(1\otimes X_2)$. Both lie in $X_{1,\mathbb Q}$. Mathlib's `H.relIndex K` counts cosets **in** $K$. Thus `firstIndex` and `secondIndex` are respectively
$$
m_1=[L_1:L_1\cap L_2],\qquad m_2=[L_2:L_1\cap L_2].
$$
`GoodPrime ψ p` says $p$ is prime and divides neither index. For example, with $X_i=\mathbb Z$ and multiplication by $2/3$, the intersection is $2\mathbb Z$ and the indices are $2,3$. This condition concerns the full character lattices. The invariant coroot indices in a weighted orbital integral have a different role.

## Comparison statements

* `PadicComparisonStatement` compares `GoodPrime` at a prime with `Isogeny.LatticeCompatible`, equality of the two $\mathbb Z_p$-spans after embedding in one $\mathbb Q_p$-space. The mathematical reason is that the two finite quotients by the intersection vanish after extension to $\mathbb Z_p$ exactly when their orders are prime to $p$. This addresses only the isogeny clause of Definition 17.4. The separate group and torus requirements in Definition 2.1 and the inequalities $p>2h_i$ of Ngô Theorem 1.12.7 are outside this comparison.
* `DenominatorStatement` asks for one $n$ prime to $p$ such that both $n\psi^*$ and $n(\psi^*)^{-1}$ come from integral linear maps. The product $m_1m_2$ works because each index annihilates its corresponding quotient. Clearing denominators matters when one wants an actual map of tori.
* `CharacterComparisonStatement` isolates the split linear step in Lemma 1.12.6. For any commutative ring $R$ in which both indices are units there is a unique $R$-linear equivalence $R\otimes X_2\to R\otimes X_1$ satisfying `IdentifiesCharacters`. This predicate prescribes the values on pairs of integral vectors representing the same element in the common rational space. Those prescriptions determine the map because $m_2L_2\subseteq L_1$. Existence follows mathematically by dividing the two cleared maps by the common unit $m_1m_2$. This formulation works for residue fields and rings of functions without any map from $\mathbb Q$ to $R$.

The file gives proposition definitions. Passage to symmetric algebras and Weyl invariants, descent and the comparison of centralizers are separate steps.
