# Finite occurrence splitting for rational standard induction

`Langlands.Endoscopy.Tempered.inductionSplitting` proves
[`InductionSplittingStatement`](InductionSplittingStatement.md). The group is
$G(k)$ for a connected reductive group over a nonarchimedean local field. We
use the canonical point topology with the stated local compactness,
nonarchimedean group and Hausdorff hypotheses. The splitting counts each
occurrence of an irreducible representation separately.

## Compact representatives and normalized induction

Let $P=M\ltimes U$ be the standard parabolic specified by the maximal split
torus, generic cocharacter and subset of simple roots. With `standardCocharacter`,
`isClosed_standard_parabolic` gives closedness of $P$ and
`continuous_standard_projection` gives continuity of the projection $m:P\to M$.
`compactSpace_leftQuotient_parabolic` applies `dynamicParabolicQuotientCompact`
to give compactness of $P\backslash G(k)$. To obtain representatives,
`compactRepresentatives` chooses a compact open subgroup $K$. By
`Induction.exists_finset_doubleCoset_cover` there is a finite set $s$ with
$G(k)=P s K$. Then $C=sK$ is compact and every $x$ has the form $p y$ with
$p\in P$ and $y\in C$.

For an admissible irreducible unitarizable complex representation $\pi$ of
$M$, smoothness pulls back along $m$ by `isSmooth_comp`. Bundle $\pi$ as a
smooth representation and let $A$ be its image under
`normalizedInductionFunctor`. Its action is definitionally `P.ind π`, the
right translation action on sections transforming by
$\delta_P^{1/2}(p)\pi(m(p))$. Three facts about this same object suffice.

* Continuity of $m$ and compactness of the left quotient give admissibility
  by `normalizedInductionFunctor_obj_isAdmissible`.
* Irreducibility gives finite length of the inducing object.
  `standard_induction_preservesFiniteLength` transports
  `dynamicInductionFiniteLength` to this standard parabolic, so $A$ has
  finite length.
* `rationalParabolicModulus` gives unimodularity of $G(k)$ and identifies
  the modular character of $P$ with the Haar modulus of conjugation on $U$.
  With the Borel measurable structure on $G(k)$, these identities allow
  `normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace` to give
  unitarizability of $A$.

Compact open subgroups are cofinal among the open subgroups. Thus
`admissibleUnitarySemisimplicity` gives algebraic semisimplicity of $A$.

## Constructing the inclusions and projections

The helper `nonempty_splitting_of_semisimple` works for any admissible
semisimple smooth complex representation $A$ of finite length. Its module over
the group algebra $R$ is Noetherian and hence finitely generated. Mathlib's
`IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp` gives an $R$-linear
isomorphism $e:A\to\bigoplus_{i\in\mathrm{Fin}(n)} S_i$ with simple submodules
$S_i$. For each $i$ the proof forms the smooth subrepresentation $B_i$
associated to $S_i$. Restricting the codomain of its inclusion gives an
$R$-linear isomorphism $E_i:B_i\to S_i$, so simplicity of $S_i$ gives
irreducibility of $B_i$.

Write $\iota_i$ and $q_i$ for insertion and evaluation in the direct sum.
The group algebra maps
$$
 j_i=e^{-1}\iota_i E_i,\qquad p_i=E_i^{-1} q_i e
$$
give intertwiners. Evaluation on a single coordinate gives $p_i j_i=1$ and
$p_i j_b=0$ for $i\ne b$. In particular $j_i$ is injective, so
`isAdmissible_of_injective` gives admissibility of $B_i$. Applying $e$ and
comparing each coordinate gives $\sum_i j_i p_i=1$. These are exactly the
identities of [`Splitting`](GenericCoefficientStatement.md). The construction
allows isomorphic summands and uses no character comparison or scalar action
on generic constituents.
