# Discrete comparisons on a parabolic source component

This is a conditional form of Arthur, *A stable trace formula III*, §5,
Lemma 5.1(a), pp. 63–69, for the discrete slices of an ordinary diagram.
A linear map \(B\) from compact-modulo-centre local tests to tests at a
global level describes the variation of the local factor. The source,
level and map are given. The hypotheses control how the global characters
restrict along this variation and along proper transfers.

`SourceDescent` specifies a class of families of global tests parametrized
by the entire local test space. At each family assume finite profiles
at its radius, a common admissible set of places, lower transfer kernel
vanishing and lifts of active proper transfers in the class. For each
ordinary character of the chosen label require an expansion of the
following kind.

* The character on the family agrees with the full representative row
  of a local distribution.
* Modulo the span of the outside distributions, this local distribution
  is in the span of exponential height twists from a bounded number of
  points in the complex torus. The bound is uniform over the characters
  at this family.

`SourceDescent.sampled` fixes a free height and restricts each of these
families to the spectral kernel at that height. Each twist orbit now
contributes at most one evaluation by `SourceTwistExpansion.evaluationSum`.
The invariant image hypothesis of `SourceLaurentFamily` gives Laurent
polynomial transforms. The places and lift conditions restrict to the
smaller families, so `LaurentDescent.sampled` applies.

Suppose the family obtained from \(B\) by extension from the level belongs
to the class at the original site, radius and label. Then `comparisons`
gives a finite set of spectral points at each free height whose vanishing
implies vanishing of the endoscopic minus ordinary slice, and also of the
residual slice in the quasisplit case.

`remove_difference` applies `SourceLaurentFamily.remove` to the composition
of `differenceForm` with \(B\). It assumes the local Laurent family and
orbital densities at central representatives of the relevant classes.
If the difference vanishes on the intersection of the spectral kernel
with the double-zero tests for the translated unipotent basis, it vanishes
on the entire spectral kernel. This implication concerns a single component
and a single level. For the stable form only the sampling result is proved
here.
