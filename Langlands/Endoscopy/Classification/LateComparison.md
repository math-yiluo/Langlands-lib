# The distinguished place in the late comparison

`LateComparisonStatement` separates two implications in the argument of Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 418–424, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §8.4, pp. 238–241. The local convention is (ECR2) in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.6, p. 22. This is a conditional reduction for a fixed key $x$ and fixed transfer choices $D$ of the packet table.

A `Fibre` carries an elliptic sum of cuspidal blocks of the standard degree over a number field, its involution (trivial except in the unitary case), a finite place and the slice of `LateExtraction`. Its distinguished tests are Schwartz–Bruhat tests supported on the specified identity subgroup of the full local group. Write $m$ for `Late.orbitCount` and $S$ for `Late.components` of this sum and group kind.

## From comparison to a local identity

`Earlier` requires the restricted comparison, vanishing of its proper terms, independence of the common auxiliary traces and the prescribed auxiliary coefficients. In addition `Matched` compares the shifted origin with transfer. For each distinguished test $f$ it requires a finite linear combination of tests $p_l$ with the same evaluations as $f$ on **all** admissible irreducible characters in the designated universe. Each $p_l$ must match a pure tensor at the Arthur representative, and the same combination of the products on the two sides must give the distinguished value at zero. These products use the original table's side packets and embedding. Existence of a spanning family with this property is an input.

With (ECR2), `Earlier` implies `Extracted`. This retains the individual Fourier identities and identifies the sum of the selected spectral coefficients over $\widehat S$ with $m$ times `arthurTrace`. The latter trace already includes the local component denominator. Even for an even orthogonal group this denominator and $m$ have different origins.

## From the local identity to forms

`Discrete` requires, for each selected auxiliary label, a finite expansion of its spectral coefficient valid for all distinguished tests. Each term is the character of an admissible irreducible model with a specified injective intertwiner into a representation carrying a positive invariant form. The nonnegative real weights allow normalization factors and repeated terms. The models and ambient spaces can have different universes. At positive degree, `Extracted` and `Discrete` imply `UnitaryMembers` on the original occurrences.

The hypotheses do not construct the globalization or identify its localization at the finite place. Those facts must be established when producing the comparison, including its auxiliary choices and the embedding in the unitary case. The discrete expansion also needs a separate argument. In particular one must justify finiteness for the selected coefficients, and account for the passage from symmetric special orthogonal tests to the indicated full-group characters. The implications use no final spectral comparison.
