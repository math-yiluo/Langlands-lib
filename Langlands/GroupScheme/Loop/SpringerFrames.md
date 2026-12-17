# Framed reductions of Springer sections

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.3.1,
p. 42, deduces the principal homogeneous space property from the
regular gerbe. This module gives the reduction step in terms of a
torsor and its section. It uses a smooth disc group \(J\) and a map
\(\theta:J\to G\) representing the stabilizer of the reference point
\(\gamma\) in the sense of `FppfTorsor.IsOrbitStabilizer`.

For a framed torsor \(X\) with Springer section \(s\), a point is an
`IsReferenceFrame` if the section takes value \(\gamma\) there.
`HasLocalReferenceFrame` requires such a point over an fppf cover.
`isReferenceFrame_iff` expresses the condition as equality of the two
maps to the pulled back space of the action, by adjunction.

Simple transitivity of \(G\) on \(X\) gives a unique element relating
any two reference frames over a test scheme. By equivariance that
element fixes \(\gamma\), so the stabilizer property gives a unique
lift to \(J\). With the local existence condition, `frameBundle` applies
`OrbitFrameTorsorStatement` as an explicit hypothesis to obtain the
torsor of frames. The punctured frame of \(X\) lifts to it.

Suppose the space of the action is separated over the disc.
`isReferenceFrame_of_along` shows that a framed map to \(X\) along
\(\theta\) from any \(J\)-torsor satisfies the frame equation.
On the puncture this follows by writing an arbitrary point as a
translate of the given frame. Flatness of the source and separatedness
of the target extend the equality to the whole disc. The map therefore
lifts to the frame bundle. Its inclusion is monic, so the lift is
equivariant and respects the punctured frame. `Along.compare` for the
identity homomorphism gives a torsor isomorphism. Consequently
`unique_reduction` gives one framed reduction and proves that every
other one is isomorphic to it.
