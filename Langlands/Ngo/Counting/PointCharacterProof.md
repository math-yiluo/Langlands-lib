# Lifting characters from continuous cohomology to geometric components

`Langlands.Ngo.Counting.pointCharacter` proves
[`PointCharacterStatement`](PointCharacter.md). The comparison in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§8.1.4 and 8.1.11–12
(pp. 137 and 139), uses characters with values in $\overline{\mathbf Q}_\ell^\times$.
The proof here works for any abelian target $D$.

## The two groups of coinvariants

Let $P=G(\bar k)$, let $c:P\to B$ be the projection to the finitely generated
geometric component group, and write $\sigma$ for geometric Frobenius and
its actions. The theorem [`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md)
gives smoothness of the discrete Galois module $P$ and surjectivity of
$h\mapsto h(\sigma h)^{-1}$ on $\ker c$.
By [`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md),
$c$ is surjective and equivariant. Thus
[`coinvariantExtension`](../../GroupTheory/CoinvariantExtension.md) gives an
isomorphism $a:P_\sigma\to B_\sigma$ taking $[p]$ to $[c(p)]$, and proves
that $T=(P_\sigma)_{\rm tors}$ is finite. Set $q(b)=a^{-1}([b])$.
In particular $q(c(p))=[p]$.

The evaluation isomorphism from
[`twistEvaluation`](../../GaloisCohomology/FiniteField/TwistEvaluationProof.md) is
$$
 e:H^1_{\rm cont}(k,P)\longrightarrow T,\qquad e([z])=[z(\sigma)].
$$
This proves finiteness of continuous first cohomology. We view elements
of $T$ in $P_\sigma$ when evaluating characters.

## Extension and restriction

For a character $\kappa$ of cohomology, the extension clause of
`twistEvaluation` gives a character $\varphi:P_\sigma\to D$ of finite
order and finite image with $\varphi(e(x))=\kappa(x)$. This clause uses
a retraction of the finitely generated abelian group $P_\sigma$ onto $T$.
Take $\chi=\varphi\circ q$. The lemma `finitePullback` preserves both
finiteness properties since precomposition is a homomorphism and the image
can only shrink. The equality $[\sigma p]=[p]$ gives invariance, and
$$
 \chi(c(z(\sigma)))=\varphi([z(\sigma)])=\kappa([z]).
$$

Conversely, for any invariant $\chi$, the character $\chi\circ c$ kills
all $h(\sigma h)^{-1}$. The lemma `factorInvariant` therefore gives a
character $\psi$ of $P_\sigma$ with $\psi([p])=\chi(c(p))$. Its restriction
to $T$ composed with $e$ induces the required character of cohomology.
The local argument `restrict` proves uniqueness. Indeed,
`pointClass_surjective` supplies a cocycle representative $z$ of each
$x$, so the lift condition forces $\kappa(x)=\chi(c(z(\sigma)))=\psi(e(x))$.

If $G$ is quasi-compact over $k$, `pointComponents` also gives finiteness
of $B$. For each $b=c(p)$, the class $[p]=q(b)$ then has finite order,
so $[p]=e(x)$ for some $x$. Every invariant lift of $\kappa$ therefore
takes the value $\kappa(x)$ at $b$. Surjectivity of $c$ proves uniqueness
on all of $B$, without any order condition on the competing lift.
