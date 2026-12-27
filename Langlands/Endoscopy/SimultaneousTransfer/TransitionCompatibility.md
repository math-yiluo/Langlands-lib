# Compatible transitions for a family of local norm charts

The local diagram in [LocalDiagram](LocalDiagram.md) allows several
embeddings of a single Levi datum. The construction here gives sufficient
conditions for its symmetry and restriction comparisons. It is derived
from the roles of these conditions in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.2.5–6 pp. 35–40, I.3.2–4
pp. 59–63 and I.4.11(i) pp. 95–96 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## An action per label

Work over a nonarchimedean local field of characteristic zero.
`LocalMatching.Automorphisms` supplies a group and a
[transition action](TransitionAction.md) together with the existence of
one rational matching pair on auxiliary points. This gives an action on
all tests and thus a family of symmetries. Identifying the group for a
particular endoscopic datum is a separate input.

For a local family $Z$, `LocalFamily.Transitions` specifies such data
for each top index and each proper label. Upstairs the source chart is
fixed with scalar one. At a proper label each group element acts on the
source by a rational twisted Levi normalizer $n$, with scalar
$\omega(n)^{-1}$ for conjugation by $n$. This is the inverse of the
character at the conjugating element in the convention $n x n^{-1}$.

`Transitions.sym` assembles these actions. A label with no proper source
comes from a unique top index by `top_iff` and injectivity. A label with
proper source has a unique such source by injectivity of `some`.
`Transitions.family` keeps the matching data and embeddings of $Z$ and
installs the assembled actions. For a symmetry of a proper label,
`common_normalizer` picks a representative in the action group and a
normalizer lifting that representative. For **every** ambient matching
and target embedding with the forward norm property, the same normalizer
and its induced permutation satisfy `LeviMatching.PairAction`. This
follows by applying `TransitionAction.pairAction` after choosing the lift.
No group homomorphism choosing the lifts is required.

## Comparisons per occurrence

`LocalFamily.Comparisons` gives two conditions.

* At a relevant embedding, `LocalMatching.LeviComparison` requires
  aligned norm charts, Galois descent of the lower chart, the root and
  pairing restrictions on extending pairs, and equality of the normalized
  factors on one extending pair if there is one. The embedding is kept
  fixed in these comparisons.
* At each other embedding, `LocalMatching.Excluded` rules out an ambient
  rational `MW.LeviNorm.D` pair over the image of any rational semisimple
  point of the downstairs target Levi. This is an explicit exclusion
  hypothesis. It does not follow from the indexing of these occurrences.

`Transitions.compatible` proves `LocalFamily.Compatible` for the
constructed family assuming these comparisons and
[`Bifactor.LeviBifactorStatement`](LeviBifactor.md). The fixed-source
comparison gives top normalization. For each relevant embedding,
[`compatible_of_aligned`](LeviNormDet.md) gives the Levi comparison and
[`forward_of_aligned`](LeviAlignment.md) gives the forward condition
needed for the common normalizer. For the remaining embeddings,
`LocalMatching.correspondence` turns an auxiliary match into a rational
MW pair. Indeed the geometric full centralizer is commutative by base
change of the regular model and `RegularModel.commute`. The auxiliary
Levi point projects to a semisimple point and projection commutes with
inclusion, contradicting the exclusion hypothesis. Hence the ambient
matching set is empty there.

`compatible_of_subset` gives the same conclusion for the original $Z$
when every prescribed symmetry is among those constructed. These
criteria leave the existence of the chart, character, matching and
comparison data as hypotheses. They concern compatibility before
passage to orbital quotients.
