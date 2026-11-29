# Finite support orbits from fixed fine levels

Let \(E/F\) be cyclic with generator \(\sigma\), where \(E\) is a finite
extension of \(\mathbf Q_p\) with supplied local-field topological data and
its \(F\)-module topology. Fix a positive-rank block shape and compact open
levels in its blocks. `SigmaDiscreteSupportTwistCoverStatement` concerns
supports given by supercuspidal factors with nonzero fixed vectors at the
specified levels. Assume the support occurs for a smooth complex
representation with an invariant unramified twist that is σ-discrete.
Each member of the finite cover is a multiset of cuspidal data of total
rank equal to the ambient rank. One unramified field character, applied
by determinant in every fine block, sends the given support to a member
of the cover. The coefficients and smooth carriers use the maximum of
the extension-field and independent representation universe parameters.

`sigmaDiscreteSupportFixedLevel` supplies finitely many irreducible
representations up to determinant twist. The proof chooses the supercuspidal
support of each representative using `glSupercuspidalEmbedding`. It identifies
the unramified character witnessing essential σ-discreteness with a
determinant-order character and applies the finite representation cover.
`supportTwistSelection_of_isUnramifiedTwistOf` and `supportTwistSelection_iff`
then use uniqueness of supercuspidal support to turn the resulting
representation twist into a twist of the support multiset.

The restriction to fixed levels in the fine blocks uses compact-level
supercuspidal finiteness and the segment description of square-integrable
representations. The σ-discrete orbit products used in that argument are
described in Henniart–Lemaire, *Changement de base et induction automorphe
pour GL_n en caractéristique non nulle* (2011), II.4.12 (printed p. 96).
The finite orbit comparison realizes the infinitesimal-character step of
Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988), §10,
Proposition 10.1 and its proof (printed pp. 224, 228).
