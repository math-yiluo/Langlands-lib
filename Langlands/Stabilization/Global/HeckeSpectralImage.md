# The parameter image on the contributing spectrum

Arthur, *The Endoscopic Classification of Representations*, §1.3, pp. 22–26, and §1.4, pp. 27–28, distinguishes the classes arising from general linear block sums from the ambient automorphic classes. The application in §3.3, pp. 138–145, and §3.4, pp. 145 and 150, needs control of the spectral terms at a prescribed class **and** radius. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 97, (4.3.22)–(4.3.23).

`HeckeSpectralImageStatement` gives a conditional route to this support assertion. It avoids the full image equivalence in `HeckeParameter.Classifies`. In particular, it makes no assertion that every twisted automorphic family has an isobaric description.

## General linear inputs

`Fits a s` says that the block sum \(s\) has the required degree and, at almost every finite place, all its cuspidal entries are unramified and its shifted characteristic polynomial agrees with the standard coordinates of \(a\). The condition uses every place of the extension above the base place and the corresponding inertia power. No self-duality is required. The following assumptions specify the part of the general linear theory used here.

* `Isobaric` assigns a block sum to each constituent with nonzero coefficient. That sum must fit every compatible realization of its outside character at an admissible level.
* `Rigid` requires two sums fitting one family to coincide. `Fits.congr` shows that fitting is independent of the representative of the class. Applying uniqueness to parameter families proves injectivity of the parameter class map. Applying it to a singleton block with the same polynomials proves `SeparatesBlocks`.
* `Duality` requires the dual block sum to fit a twisted family whenever the original sum fits. `Separates` detects the Frobenius classes from their standard coordinates almost everywhere. The infinitesimal weight dictionary `Weights` is the one from `HeckeSupported`.

These are explicit hypotheses. The isobaric existence input concerns only the contributing constituents. The uniqueness and duality inputs quantify over arbitrary compatible families and block sums satisfying the indicated conditions.

## Recovering both labels

Suppose that the coefficient function at \((\nu,c^V)\) is nonzero and the outside character is realized by \(a\). A nonzero entry supplies a constituent with this infinitesimal character and outside label. The aligned spectral identity forces \(a\) to be twisted by `part_twisted`. Consequently the sum fitting this constituent and its dual both fit \(a\). Rigidity makes the sum self-dual. The standard-coordinate comparison of `HeckeBlocks` identifies the parameter class with `classOf a`. The weight dictionary at the same constituent gives the equality of radii. This is `Inputs.pair_image`, which holds even if the virtual trace at the pair cancels on a particular test.

For a displayed expansion, every nonzero level coefficient has a nonzero partial trace in its fibre, and hence a nonzero coefficient function there. The constituent theorem on left fixed tests gives automorphic occurrence, and the preceding argument gives the unique parameter. Pushing forward to global classes preserves the support bound. It follows that the ambient component at a pair outside the simultaneous image is zero.

`LevelUnique` asks that at a specified admissible level there be at most one automorphic family above a given **parameter** class. With this additional assumption the level sum for that parameter reduces to its value on this family, or zero for an empty fibre. The support argument itself uses no such uniqueness at a fixed level.
