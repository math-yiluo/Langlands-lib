# The minimal parabolic for contraction

The one-field construction here packages the geometry for the principal series in `FacetHeckeRealization`. It assumes the normalizer lift and subsystem bounds statements.

Choose the maximal split torus given by specialness. Its centralizer admits a restricted chart with precisely the minimal roots. Take the generic cocharacter pointing into the adapted chamber. Its dynamic parabolic is minimal and contained in the prescribed parabolic, and its centralizer is the chosen minimal Levi. Evaluation at a uniformizer gives a contracting element whose inverse lifts the positive translation.

Minimal Levi points normalize the torus. The motion and character calculations of `FacetBernsteinTranslations` give their translations and conversely produce a minimal Levi representative for each translation. The projected height formula identifies the height in the given Levi. Two limit results for the same cocharacter give convergence of conjugates of parabolic elements to the centralizer and existence of a parabolic point in a compact set whose conjugates meet a fixed compact set for all large powers.

The conclusion retains an implication from the covering by the parabolic times the special compact to the existence of the corresponding `LocalParabolic`. Once this covering is available, the rational Levi existence theorem applied to the minimal parabolic supplies its Levi and hence the local parabolic data.
