# Joint continuity of differentiated families

For the auxiliary identifications of Mœglin–Waldspurger, vol. 1, I.2.5,
pp. 38–39, it is useful to test continuity in terms of functions on the
group. The following criterion follows from the topology in
[ArchTest](ArchTest.md).

For a word $w$ of Lie algebra elements, `Space.wordMap w` sends a test
$f$ to the continuous function $D_w f$ on the group, with the compact-open
topology. Restriction to any compact set is a coordinate of the derivative
map defining the test topology. This proves continuity of `wordMap`.
When the group is locally compact, continuity of evaluation then gives
joint continuity of $(f,x)\mapsto D_w f(x)$ for every $w$.

`ContinuousWords` expresses this joint continuity for an arbitrary
family of smooth functions indexed by a topological space. It is preserved
by addition, constant complex scalar multiplication and differentiation
in a fixed Lie direction. For the last assertion, append that direction
to the word.

Suppose a complex linear map $T$ between two test spaces has the
following properties.

* For every compact support bound downstairs in the source, there is a
  single compact bound downstairs for the images of all tests in that stage.
* Every $(f,x)\mapsto D_w(Tf)(x)$ is continuous.

Then `Space.continuous_of_words` proves that $T$ is continuous. On each
stage, restrict the jointly continuous functions to compact sets upstairs
and curry to obtain the continuous coordinates of the output stage.
Compose with the stage inclusion and apply the universal property of the
locally convex inductive limit.
