# Factoring the denominator along a gallery

`rootDenominator` proves `RootDenominatorStatement` assuming `StandardCompositionStatement`. The argument combines the one-variable continuation in `rankOneFraction` with the last-wall construction and Laurent identities in `GalleryDenominator`.

For a continuation from a chart to itself, compare two twists where the integral realizes the fraction. It suffices to evaluate the image sections on compact elements $k$ by the chart factorization. At a representative $w$ of an integration variable, use $wk=1\cdot w\cdot k$ in that same chart. The height of the Levi component is zero, so the two integrands agree. Uniqueness of the weak integral and injectivity of the target coordinates give equal operators. The continuation thus has constant value near a point of convergence with nonvanishing denominator. Laurent uniqueness gives the required identity with empty product.

For $P\ne Q$, take a penultimate chamber $T$ and a root $\beta$ as in `last_crossing`. The inclusion $T\setminus P\subseteq Q\setminus P$ is strict since $\beta$ belongs only to the latter set. Choose full Euclidean fixed coordinates at $T$. The common compact subgroup contains the chosen level, so `standardIntertwining` supplies continuations for both steps and open dense regular sets on the unitary torus.

Apply strong induction on the number of separating roots to the first step $P\to T$. For $T\to Q$ choose a continuation with denominator nonzero at a point of convergence, and apply `rankOneFraction` there. The new fraction $D$ is still a continuation and its denominator is nonzero at that point. Its frequencies lie on the line of the negative restricted root, hence on the required line for $\beta$.

Intersect the regular sets for the first step, $D$, and the given continuation from $P$ to $Q$. On this nonempty open set the composition hypothesis gives equality up to a fixed nonzero scalar, since $T$ is between $P$ and $Q$. `HasRootDenominator.extend` inserts the denominator of $D$ at $\beta$, fills any other missing factors with $1$, and extends the cross-multiplied identity to all complex twists.
