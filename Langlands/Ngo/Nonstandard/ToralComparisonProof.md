# Comparison of paired toral functions and Weyl invariants

`Langlands.Ngo.Nonstandard.toralComparison` proves
[`ToralComparisonStatement`](ToralComparison.md). This is the split affine
algebra argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§1.12.4–5 and the proof of Lemma 1.12.6, pp. 24–25
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The direction on functions agrees with the character pullback in the proof of
that lemma. Passage to spectra, the outer twist and the discriminant comparison
are separate steps.

## Lifting the comparison

Let $F=\psi^*:X_{B,\mathbb Q}\to X_{A,\mathbb Q}$ and identify both
lattices with their rational images. Assume the two indices of
$X_A\cap F X_B$ in $X_A$ and $F X_B$ are units in the commutative ring $R$.
By [`characterComparison`](CharacterComparisonProof.md) we have an isomorphism
$$
 e:R\otimes_{\mathbb Z}X_B\longrightarrow R\otimes_{\mathbb Z}X_A
$$
sending $1\otimes x$ to $1\otimes y$ for each integral pair with $F x=y$.
`exists_toralEquiv` lifts $e$ and its inverse to algebra maps between the
symmetric algebras $P_B$ and $P_A$. Each composite is the identity on the
image of the generating module, hence on the entire algebra. The resulting
isomorphism $t:P_B\to P_A$ takes $\ell_B(x)$ to $\ell_A(y)$ on those pairs,
where $\ell$ denotes the linear form of a character.

## Testing on the intersection

`ext_on_intersection` shows that two algebra maps $P_B\to P_A$ agree if
they agree on $\ell_B(x)$ whenever $F x\in X_A$. In fact, put
$m_2=[F X_B:X_A\cap F X_B]$. For every $x\in X_B$ the relative index
formula gives $F(m_2 x)\in X_A$. Agreement on $\ell_B(m_2 x)=m_2\ell_B(x)$
implies agreement on $\ell_B(x)$ by cancellation of the unit $m_2$ in $R$.
Now [`toralAlgHom_ext`](../ToralQuotient.md) applies. This proves uniqueness
of $t$ among all algebra isomorphisms satisfying `IdentifiesLinear`.

`IdentifiesLinear.naturality` uses the same test for any such $t$. Suppose
$u$ and $v$ are integral endomorphisms with $u_{\mathbb Q} F=F v_{\mathbb Q}$.
For an integral pair with $F x=y$ we have $F(v x)=u y$. Thus both
$\operatorname{Sym}(u_R)t$ and $t\operatorname{Sym}(v_R)$ send $\ell_B(x)$
to $\ell_A(u y)$. The test gives equality on every polynomial.

## Restriction to invariants

The theorem [`weylComparison`](WeylComparisonProof.md) supplies an isomorphism
$E:W_A\to W_B$ whose corresponding actions satisfy the rational square.
Naturality gives $w(t f)=t(E(w) f)$ for all $w\in W_A$ and $f\in P_B$.
Consequently $t$ sends $W_B$-invariants to $W_A$-invariants. Conversely,
for $g$ fixed by $W_A$, write any $w'\in W_B$ as $E(w)$. Then
$$
 t(w' (t^{-1}g))=w g=g=t(t^{-1}g),
$$
so injectivity shows that $t^{-1}g$ is fixed by $w'$. This proves the
subalgebra equality $t(P_B^{W_B})=P_A^{W_A}$ in `map_invariants`.
The isomorphism onto the image therefore gives the required restriction.
Its values in the ambient algebra determine it uniquely because the inclusion
of the invariant subalgebra is injective.
