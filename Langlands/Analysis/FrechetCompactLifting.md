# Compact lifts along open linear maps

`Langlands.Analysis.FrechetCompactLiftingStatement` states that every compact subset of the target of an open continuous real-linear surjection has a compact lift. The domain is a complete first-countable locally convex space with its additive uniformity. The target has a first-countable Hausdorff topology for which addition and negation are continuous.

`exists_compact_lift_of_isOpenMap` uses successive finite approximations in zero neighborhoods. At each step, a finite open cover gives finitely many possible lifts of approximate values. Every residual belongs to a compact set obtained by intersecting the difference set with a smaller closed zero neighborhood. Openness keeps that neighborhood inside the image of the next domain neighborhood. This follows the compact-lifting argument in footnote 11. [Serre's Exposé 16, pp. 16-6–16-7](https://www.numdam.org/item/SHC_1953-1954__6__A16_0/)

The approximations give a Cauchy sequence of partial lifts for each point of the compact set. For each fixed stage, all limits lie in finitely many translates of the closure of the corresponding zero neighborhood. This makes the set of limits totally bounded. Its closure is compact by completeness. Intersecting with the inverse image of the original set gives a compact set whose image is exactly the original set.
