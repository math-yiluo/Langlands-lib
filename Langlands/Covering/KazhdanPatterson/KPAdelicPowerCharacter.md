# Adelic power coroot characters

The root characters used in the Euler factors in Kazhdan–Patterson,
*Metaplectic forms* (1984), Proposition II.1.2 and the following discussion,
are obtained by evaluating inducing data on power coroots. The module
constructs the resulting Hecke character for the number-field adelic
Hilbert-symbol cover, with the local Steinberg defects identified with
the inverse Hilbert symbols.

The local sections of a restricted family lie in the lifted levels almost
everywhere. Taking their componentwise \(n\)-th powers at the transvection
with parameter \(t/n\) gives a restricted family. Its image in the adelic
cover is the canonical adelic root lift, since the central kernel is killed
by \(n\).

The local Weyl and coroot words therefore map to the adelic words.
`exists_kpAdelicWeylRootLift_family` and `exists_kpAdelicCorootLift_family`
give these restricted representatives and their evaluations at all places. The
coroot defect is the inverse Hilbert symbol in the level-normalized
coordinates. On \(n\)-th powers it is trivial by bilinearity and the
exponent of the coefficient group. Componentwise multiplicativity then
gives `kpAdelicPowerCorootHom`.

Continuity uses the supplied topological group structures on the local
covers, with lifted levels open at almost every place and local
projections that are local homeomorphisms. With a splitting over the
rational embedding, rational compatibility of the coroot word sends
each principal idele to the split rational diagonal with entries
\(a^n,a^{-n}\) at the root positions. The inducing character is trivial
on these lifts in its domain. This gives
`kpAdelicPowerHeckeCharacter` on the idele-class group, with value on an
idele class equal to evaluation on the lifted power coroot.
