# Full and neutral centralizers in an elliptic trace fibre

`Langlands.Endoscopy.EllipticSL2.models` proves [ModelsStatement](Models.md).
Let $F$ be a field of characteristic zero, $d$ a nonsquare in $F$, and
$z=a+b\eta$ a norm-one unit with $\eta^2=d$ and $b\ne 0$. Set

$$
  \gamma=M_d(z)=\begin{pmatrix} a&b\\db&a\end{pmatrix}.
$$

Take any $\delta\in\mathrm{SL}_2(F)$ with the same trace as $\gamma$.
Write $G=\mathrm{SL}_{2,F}$, $e=$ `rationalMatrix F` and $p=e^{-1}(\delta)$.
The proof transports the entire centralizer functor to $p$. This lets us
use the same torus to construct a regular model and to identify the
centralizer in every semisimple model.

The matrix convention and the use of $\mathrm{GL}_2(F)$ to move within a
stable class follow T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, §2.2, pp. 52–54, especially (2.2.1) on p. 53 and the
torus embedding in Example 3.37 on p. 74 (`singapore-endoscopy-beyond-2024`,
PDF pp. 65–67 and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The passage to the [transfer models](../SimultaneousTransfer/Source.md)
uses the following scheme arguments.

## Transport by a general linear matrix

The matrix equivalence $e$ reads coordinates on the affine test algebra
$F$. The [norm-one embedding](Scheme.md) instead computes the matrix of
its rational section by transporting global sections through
$\Gamma(\operatorname{Spec} F,\mathcal O)\simeq F$. The lemma `affine_entry`
identifies the image of each affine entry under the inverse ring
isomorphism with the pullback of the universal entry. Passing from a
section to its affine point leaves the underlying scheme map unchanged,
so `rationalMatrix_eq_root` identifies the two matrix conventions. In
particular, `rationalSection d z` has matrix $\gamma$ under $e$.

By [conjugacy](ConjugacyProof.md) there is a $g\in\mathrm{GL}_2(F)$ with
$g\gamma g^{-1}=\delta$. To restrict conjugation by $g$ to $G$, write
$\iota$ for its inclusion into $\mathrm{GL}_{2,F}$. On every relative
test scheme $X$, `mem_inclusion_iff` identifies the image of $\iota$ with
the determinant kernel over $\Gamma(X,\mathcal O_X)$. The determinant is
unchanged by conjugation. Thus $\iota$ and $\operatorname{Int}(g)\circ\iota$
represent the same subgroup functor. The unique comparison of these
representations gives an automorphism $A$ of $G$ satisfying
$\iota\circ A=\operatorname{Int}(g)\circ\iota$ (`restrict_inner`).
The general linear analogue `glMatrix` of $e$ takes $\iota$ to the usual
inclusion of matrix groups. Its injectivity and that of the matrix
inclusion give $A(\texttt{rationalSection}\ d\ z)=p$ (`exists_transport`).

By [scheme](SchemeProof.md), the norm-one torus $T$ embeds as the full
centralizer of that section. Composing this embedding with $A$ gives a
closed embedding $j$ of $T$ into $G$. The lemma
`isRepresentedBy_pointCentralizer_comp_iso` shows that $j$ represents the
centralizer of $p$, with equality on all test schemes.

## The preserved Borel pair and regularity

For the identity twist, the fixed subgroup of `adjointAt` is the point
centralizer since $pxp^{-1}=x$ is equivalent to $xp=px$ on every test
(`fixed_refl`). Since $p$ commutes with itself, it lifts to $s\in T(F)$.
Any point centralizing $j(T)$ commutes with the pullback of $j(s)=p$,
so it belongs to $j(T)$. Commutativity gives the converse. This proves
self-centralization, hence maximality even after extension to $\bar F$ by
[isMaximalTorus_baseChange_of_torusCentralizer_eq](../../GroupScheme/Torus/MaximalSelfCentralizing.md).

Over $\bar F$ the torus is smooth, connected and solvable. The ambient
group is affine and locally of finite type, so the
[Borel containment theorem](../../GroupScheme/Absolute/BorelContaining.md)
provides a Borel subgroup $B$ and a factorization of $j_{\bar F}$ through
$B$. Conjugation by $p$ base changes to conjugation by the image of
$s_{\bar F}$. Conjugating inside $T_{\bar F}$ by this section and inside
$B$ by its image gives the two automorphisms required by
`TwistedSemisimple`. Naturality of inner conjugation gives both inclusion
identities (`semisimple_of_torus`).

The torus is smooth and affine, and its identity-component inclusion is
an isomorphism by connectedness. These facts supply the `RegularModel`.
For any `SemisimpleModel`, the full group $Z$ represents the same fixed
subgroup as $T$. Uniqueness of representing objects yields $Z\simeq T$,
so $Z$ too is a torus (`models_of_torus`).

## Rational subgroups

Precomposing the inclusion of $Z$ with the isomorphism $Z^\circ\to Z$
leaves its image unchanged. Evaluating on the base and applying
[schemeCentralizer](../SimultaneousTransfer/SchemeCentralizer.md) gives
`neutral_eq`, the equality of `neutralPoints` with the full rational
stabilizer. Under $e$, the condition $x^{-1}px=p$ becomes commutation
with $\delta$, giving the subgroup $C_{\mathrm{SL}_2(F)}(\delta)$.
For $\delta=\gamma$, [commute_embed_iff](RegularProof.md) recovers a
norm-one parameter for every commuting matrix, and all such matrices
commute by commutativity of the norm-one group. Thus this subgroup is
exactly the range of `embed d`. These equalities identify the subgroups
used in the orbital quotients and make no assertion about measures.
