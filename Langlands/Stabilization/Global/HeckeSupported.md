# Twisted automorphic support of the joint expansion

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 138–144, uses automorphic classes for the ambient triplet and the uniqueness assertions of §1.3, pp. 22–23. In the preliminary comparison both \(t\) and \(c\) enter the expansion. See §3.4, pp. 145 and 150, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 97, (4.3.22)–(4.3.23). `HeckeSupportedStatement` is a deduction for the ambient linear group in the adelic spectral model. The field of its linear parameters can be the ground field or an extension.

## Why transfer supplies the twist

Consider the common representative over Frobenius in `FrobeniusEmbedding.Matches`. Write \(y\) for its ambient matrix coordinate, \(\theta\) for the matrix realizing the dual automorphism, and \(s\) for the twisted element of the endoscopic datum. The conjugation and cohomology laws of `EndoscopicDatum` in `Langlands.Endoscopy.Data.Basic` give
\[
 s y s^{-1}=a'(\mathrm{Fr})y,\qquad
 a'(\mathrm{Fr})=a(\mathrm{Fr})z y z^{-1}y^{-1}
\]
with \(z\) central in the dual group. Since \(s\theta^{-1}\) belongs to the dual group, so does \(g=z^{-1}s\theta^{-1}\). Commuting \(z^{-1}\) with \(a(\mathrm{Fr})\) gives
\[
 g(\theta y\theta^{-1})=a(\mathrm{Fr})y g.
\]
The embedding identifies \(a(\mathrm{Fr})\) with the prescribed central twist. This proves `twisted`, and `matches_twisted` applies it at every place outside the indicated finite set.

`part_twisted` uses the identity on pairs `B.SpectralIdentity d`. If a realizing family for a nonzero part failed the twist test, no transfer row could match that pair. Indeed, the local character evaluations separate classes outside the base set. Consequently `unique` identifies any other realization of the same character with the given family, once the ambient Satake data are identified by `Alignment`. Each summand of the transfer would then vanish. This argument only uses nonvanishing of the total part to rule out vanishing of every summand.

## Representation and classification inputs

The test chart, inversion on the split centre, `M.Realizes`, alignment and the spectral identity are hypotheses. `FromForms` supplies a finite-action realization for each representation with nonzero coefficient. The named `HeckeConstituentStatement` gives the automorphic occurrence of a realizing family and an index with the specified pair of labels when the partial trace is nonzero on a left invariant test.

`Weights` identifies the infinitesimal character space with that for the linear group and compares imaginary norms on highest weights of contributing indices. If an outside character of such an index realizes a compatible family at an admissible level and its class is \(c(\psi)\), the weight of \(\psi\) must describe the same infinitesimal character. These are hypotheses on individual representations, independent of the values of their characters on tests.

`on_display` uses the chart and the zero-height trace comparison to obtain a nonzero partial trace from a nonzero joint term. The family on the display already has central compatibility. Automorphic occurrence, the twist calculation and the two weight conditions now give `HeckeLevi.GLLabels` on every display, including displays with extra zero parts.

## Passing to the radius and class

The second conclusion additionally assumes `Φ.Classifies O`, the invariant and stable expansions `P.Expansions`, the level expansions and the fixed-radius comparison on every display for the same invariant forms. These expansion hypotheses have the form supplied by `HeckeCanonicalStatement`. At every admissible level `HeckeTransferred.display` provides a display of the nonzero parts. Applying `heckeAmbient` proves `Support` at each nonnegative \(t\). The level support is automorphic. Every nonzero level or global coefficient determines a unique \(\psi\) with the prescribed **pair** \((t,c)\), and the global component vanishes off this image.

`HeckeSystem.single_of_expansions` then yields `Φ.Single`. At a given level there is at most one automorphic family above \(c(\psi)\). Its coefficient at \(t(\psi)\) gives the specialized invariant form on level tests, and absence of such a family gives zero. None of these assertions requires every parameter to contribute.
