# Recognizing first-root directions from the two point evaluations

This module derives the root test needed in the placed reflection calculation for the comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164. It uses the first-root and connected-centralizer descriptions of a diagram.

`firstDirection` takes a root on the first simply connected cover to the indivisible direction of its barred root. The known positive multiple giving `first_onRay` and the descriptions of single and double centralizer roots identify this direction uniquely. For any orbit contributing a first root, its norm and twice its norm have the same indivisible direction. The orbit description `First` gives the following alternatives for the geometric and dual norm evaluations.

* The pair $(1,1)$ is allowed on every direction.
* The pairs $(1,-1)$ and $(-1,1)$ are allowed precisely when the direction is multipliable.

Here the alternatives describe membership in the first-root range. `firstDirection_range` proves both implications. In one direction it reads the orbit of a first root using uniqueness of the direction. In the other it computes on the chosen orbit of the given direction and uses surjectivity of the root correspondence on the first cover.

`GeometricWords.first_iff` applies the criterion to the row transported by the placement. It assumes the geometric norm evaluation and allows either orientation for the dual evaluation, since inversion preserves both sign tests. The sign characterization on the placed row then identifies first roots for the original torus point. `Direction.ofFirst` uses this to build a direction from a first-root index, its projected direction and the two chamber sections.
