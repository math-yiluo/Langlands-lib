# Evaluation at the marked section of a test family

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7,
pp. 62–63, considers centralizer torsors framed at a section. This module
derives a criterion for uniqueness of arrows on each test scheme and a
way to combine that criterion with representability of the classes.

Take a family parameter $a$ on a curve $X$ over a base, a commutative
group scheme $J$ over the coefficient scheme, and a mark $x$ over the
parameter space $A$. For each $T\to A$, let $U$ denote the test curve
viewed over the coefficient scheme by the restricted parameter. Denote
its marked test by $Z\to U$. `markedEvaluation` restricts a morphism
$U\to J$ over the coefficient scheme to $Z$.

`FramedTorsor.sectionsEquiv` identifies sections of the pullback group
with such morphisms by the two projections of the fibre product. The
pullback adjunction on $Z$ identifies evaluation on the pulled-back group
with composition by the marked map. Thus `evaluate_injective_iff` transports
injectivity in both directions. For $J$ flat and locally of finite
presentation, `rigidified_thin_iff` combines this with `FramedTorsor.thin_iff`.
Every pair of objects of `rigidifiedFiber` over $T$ has at most one arrow
between them precisely when `markedEvaluation` is injective over $T$.

`RigidifiedRepresentation.ofEvaluation` uses only the sufficient direction,
which requires no flatness or presentation hypothesis on $J$. Given
injectivity on all tests and a smooth commutative group scheme representing
the classes compatibly with contracted products, it supplies the full
`RigidifiedRepresentation`. The existence of that scheme and injectivity
for any particular family remain hypotheses here.
