# Fixed objects and twists on coarse points

Let \(P\) act on \(M\), with a group automorphism \(\sigma\) and a
permutation \(\tau\) satisfying \(\tau(hm)=\sigma(h)\tau(m)\).
`actionFrobenius` acts by \(\tau\) on the objects and by \(\sigma\)
on the labels of the action groupoid \(D\). A fixed object for this
functor is a point \(m\) with an isomorphism \(\tau m\to m\) labelled
by \(p\). Thus \(p\tau m=m\). A morphism with label \(h\) satisfies
\[
 m'=hm,\qquad p'\sigma(h)=hp.
\]
`readTwist` retains \(m,p\) and each arrow label. The first part of
`CoarseTwistsStatement` says this functor is an equivalence with
`TwistedGroupoid`. Indeed the structure isomorphism is recovered from
its label, and the square above is exactly the twisted conjugation rule
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–3,
pp. 136–137.

The second part allows \(M\) to be a set of coarse points. Suppose a
groupoid \(C\) with endofunctor \(F\) maps to \(D\) by a full,
essentially surjective functor \(\pi\) with a specified isomorphism
from `actionFrobenius` after \(\pi\) to \(\pi\) after \(F\). Suppose
each group of automorphisms over the identity is finite. If the twist
groupoid is finite, so is `IsoAlgebra F`, and their weighted cardinalities
agree for every weight on the twists pulled back by this comparison,
over a characteristic-zero field. This follows by invariance under the
first equivalence and `FixedGroupoidMassStatement`. In particular the
source count retains all inner arrows in a transporter over a given
label, as needed for the stack setting of §8.1.1.
