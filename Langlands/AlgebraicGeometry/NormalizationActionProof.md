# Lifting group actions to a finite normalization

`Langlands.AlgebraicGeometry.normalizationAction` proves
[`NormalizationActionStatement`](NormalizationAction.md). Let $Y$ be reduced
and Noetherian, and let $\xi : Z \to Y$ satisfy `IsCurveNormalization`.
Both parts use the [comparison and uniqueness theorems](CurveNormalizationProof.md)
for finite normalizations. They allow several irreducible components.

## Lifting an automorphism and an action

For $a \in \operatorname{Aut}(Y)$, the composite $a \circ \xi$ is finite and
has the same normal source as $\xi$. It is birational by
`IsCurveNormalization.isBirational`, `isBirational_of_iso` and
`IsBirational.comp`. Thus `isCurveNormalization_iff` shows that $a \circ \xi$
is another normalization of $Y$. Comparing it with $\xi$ by
`IsCurveNormalization.existsUnique_iso` gives a unique automorphism $b$ of $Z$
with $\xi \circ b = a \circ \xi$. This proves `IsCurveNormalization.existsUnique_aut`.

Given $\rho : \Gamma \to \operatorname{Aut}(Y)$, choose this lift $\sigma(g)$
for each $\rho(g)$. The identity of $Z$ lifts $\rho(1)$, so uniqueness gives
$\sigma(1)=1$. In `CategoryTheory.Aut`, multiplication applies the right
factor first. The two equivariance equations therefore give

$$
\xi \circ \sigma(g) \circ \sigma(k)
= \rho(g) \circ \xi \circ \sigma(k)
= \rho(gk) \circ \xi.
$$

Uniqueness gives $\sigma(g)\sigma(k)=\sigma(gk)$, so these lifts define a
homomorphism. Any other equivariant homomorphism agrees at every element
of $\Gamma$ by the same uniqueness, hence equals it by `MonoidHom.ext`.

## Restriction to a normal open

Let $V \subseteq Y$ be a normal open. It is locally Noetherian and is
quasi-compact because $Y$ is Noetherian. Thus $V$ is Noetherian, and it is
reduced by normality. The restriction $\xi_V : \xi^{-1}(V) \to V$ is finite,
its source is open in the normal scheme $Z$, and it is birational by
`IsBirational.morphismRestrict`. The characterization `isCurveNormalization_iff`
now applies to both $\xi_V$ and $1_V$. The comparison isomorphism $e$ satisfies
$1_V \circ e = \xi_V$, so $\xi_V$ itself is an isomorphism. This proves
`IsCurveNormalization.isIso_morphismRestrict`.

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §§5.4.1–5.4.2, p. 95, the group is $W \rtimes \Theta$ and
$Y$ is the cameral curve after the indicated étale base change. The first
part gives the induced action in §5.4.2. The second applies over the étale
locus of §5.4.1, where the curve is smooth and hence normal. The retained
source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
