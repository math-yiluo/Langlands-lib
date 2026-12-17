# Recovering the torsor from the orbit

`orbitGerbe` proves `OrbitGerbeStatement` using `twistedTorsorStatement`
from `TorsorTwistProof` for the contracted product.

`orbitGerbe_of_twist` proves `OrbitGerbeStatement` assuming
`TwistedTorsorStatement`. This is the groupoid argument for neutrality
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2,
Proposition 2.2.1.

Take a quotient object \(A=(P,a)\) admitting a local frame over \(y\).
For any two frames, simple transitivity of \(G\) on \(P\) gives a
unique translation between them. Equivariance implies that translation
fixes \(y\), hence comes from a unique point of \(H\). Conversely the
\(H\)-action preserves frames. Apply `orbitFrameTorsor` to the maps
\(a\) and the constant map with value \(y\). This gives a genuine
\(H\)-torsor of frames by `HasLocalFrame.bundle`.

An equivariant frame map from any \(H\)-torsor factors through this
bundle and induces an isomorphism onto it. Hence two such maps into
the same object determine a unique arrow between their sources.
This is `IsFrameMap.lift`.

Use `OrbitPresentation.nonempty_of_twist` to choose presentations.
Their universal extension property defines the induction functor on
arrows and proves its composition and identity laws. The uniqueness
in `IsFrameMap.lift` gives faithfulness and its existence gives
fullness. Each induced object has a frame over the inducing torsor.
Conversely the frame torsor of \(A\) supplies a map into \(A\) from
its induced object by the extension property. It is invertible in
the quotient groupoid, giving the essential image assertion.
