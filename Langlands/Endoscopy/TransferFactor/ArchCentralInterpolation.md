# Simultaneous interpolation at rational conorms

Keep the evaluation coordinates, invariant factors away from the chosen
places and orbital measures of `ArchCentralConorm`. A row is a tuple of
strongly ambient-regular rows with both choices of representatives at
each place. A linked conorm is allowed to be singular.

For a family \(f\) of source tests and a family \(g\) of auxiliary tests,
`sourceRows` and `targetRows` are the respective functions of the row \(r\)
\[
 E_f(r)=\prod_i \operatorname{transferSum}_i(f_i,r_i),
 \qquad
 E_g(r)=\prod_i \operatorname{stableOrbitalIntegral}_i(g_i,r_i).
\]
These are the raw quantities of `Transfer.Archimedean.Matches`. In particular
the discriminant ratio belongs to the source coefficient.

`Coordinates.JointInterpolation` asks, at each linked conorm with specified
orbital data, for a common finitely supported coefficient family \(c\) on
the rows, so that
\[
  O_{\rm special}(e.\mathrm{source}(f))=\sum_r c_r E_f(r),\qquad
  O_{\rm stable}(e.\mathrm{target}(g))=\sum_r c_r E_g(r)
\]
on any prescribed finite lists of \(f\)'s and \(g\)'s. The coefficients
may depend on the two lists together. The lists need not consist of
matching tests. `StableInterpolation` asks for the target equality alone.

`pureMatching_of_joint` proves `Coordinates.PureMatching` by taking one
matching pair as the two lists. Every summand agrees by local matching.
Thus joint interpolation gives the unaveraged comparison, including at
singular linked conorms, as an input to `Coordinates.weighted`. Obtaining
`MatchesTranslates` by this route also uses cancellation of the multiplier.

`joint_iff` proves that **if every local source test has a matching target**
then joint interpolation is equivalent to `PureMatching` together with
stable interpolation. To prove the reverse implication choose a matching
target for each source test. Replace all the source entries by those
targets in the sample list. This leaves their regular row functions
unchanged, and `PureMatching` identifies their special orbitals with the
stable orbitals on the new list. Stable interpolation now suffices.
These implications leave the construction of singular orbital expansions
and the local existence hypothesis of the converse separate.

## Linear algebra

The general definition `Interpolates E d` allows arbitrary test parameters
\(x\) and row functions \(E_x\). A disjoint union of the two parameter
sets implements joint interpolation. The following internal criteria use
only linear algebra over \(\mathbb C\) and the topology on finite powers
of \(\mathbb C\).

* `of_tendsto` allows a common net of finite linear combinations converging
  pointwise to the prescribed values along a nontrivial filter. On a finite
  list its range lies in the image of a linear map into a finite-dimensional
  space. The image is closed, so it contains the limit. Conversely,
  `eventually_exact` constructs a net indexed by finite lists under inclusion.
* `iff_relations` characterizes interpolation by preservation of every
  finite linear relation among the functions \(E_x\). Necessity follows
  by interchanging two finite sums. For sufficiency, a vector outside
  the finite sample image would admit a separating linear functional
  vanishing on that image. Evaluation on each single row produces a
  relation contradicting the hypothesis.
* `of_linear` applies this criterion to any algebraic linear functional
  of the row functions. No topology on the parameter set is required.
