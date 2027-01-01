# Haar measures for two coordinates of the same germ

This auxiliary comparison makes explicit the Haar choices in the regular
coefficient calculation of AGIKMS, Appendix D, §§D.2 and D.4. A local
character expansion starts with a group Haar measure and a possibly
independent measure in its Fourier transform. A matrix calculation uses
a self-dual Lie algebra measure in exponential coordinates. The two charts
can be normalized together before choosing the regular orbit measures.

Start with a `GermModel` over a complete nonarchimedean local field of
characteristic zero with ultrametric norm, using a two-sided group Haar
measure. Suppose the group and linear coordinates are related to a second
chart by a topological group isomorphism and a continuous linear equivalence.
The charts agree under these maps near zero, and the pairing pulls back to
the pairing of the model. The second chart sends zero to the identity and
realizes the exponential in a complete normed algebra through a linear
embedding and a group homomorphism into the multiplicative monoid.

There are positive real factors \(c,d\) such that the following conclusions
hold simultaneously.

* Multiplying the original Fourier measure by \(d\) gives the self-dual
  measure for the given character and pairing. Its pushforward is the
  self-dual measure for the second pairing.
* Multiplying group Haar measure by \(c\) gives the corresponding volumes
  on all sufficiently small compact open sets in each chart. The equalities
  hold uniformly for all conjugates of their images.
* With these measures, multiplying every regular and lower coefficient by
  \(c/d\) gives the character expansion for the original family in the
  original chart. The orbital distributions and their dimensions stay
  fixed. Every quotient orbital distribution for the old group measure
  is still a quotient orbital distribution for the rescaled one.

The volume comparisons are local. The conclusion keeps the same additive
character on both sides and makes no initial proportionality assumption
between the two chart volumes.
