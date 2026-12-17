# Coherence from the universal property of induction

`sectionGerbeCoherence` proves `SectionGerbeCoherenceStatement` using
`FppfTorsor.twistedTorsorStatement` for the contracted product.

`sectionGerbeCoherence_of_twist` reduces `SectionGerbeCoherenceStatement`
to `TwistedTorsorStatement`. It strengthens the fibrewise induction argument
of `SectionOrbitGerbeReduction` by retaining the universal property of each
induced object.

For every test \(X\) over the parameter scheme and every section stabilizer
torsor \(Q\) on \(X\), choose an `OrbitPresentation`. Smoothness of the
stabilizer follows by pulling back the smooth orbit. Its closed immersion
into the affine group gives affineness. Thus the contracted product
construction applies on every test scheme. The fibrewise induction theorem
gives full faithfulness, and the local frame criterion identifies the
essential image with the prescribed value of the invariant.

Given \(f:X\to Y\) and a torsor on \(Y\), its frame map pulls back to a
frame map by `reindex_section_frame`. Extend this map uniquely from the
object induced by the restricted torsor to the restricted induced object.
This gives an isomorphism since the quotient is a groupoid.

To compare arrows out of an induced object, it suffices to compare their
composites with its frame map. For a restricted target we may further
project to the original torsor since the other projection is prescribed.
On these projections naturality follows from naturality of the original
frame maps. The identity comparison projects to the original frame map
after the torsor projection. For two restrictions, both composites give
the original frame map preceded by the two successive projections. This
proves both coherence laws for the chosen comparisons.
