# Representing frames by a smooth torsor

This is a general form of the construction of a torsor under the
stabilizer of a section in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §2.2, Proposition 2.2.1, printed p. 31. In the application,
`a` evaluates an equivariant map on a point of the torsor, and `d` is
the chosen point of the section pulled back to that torsor.

Let \(k:H\to G\) be a homomorphism of group schemes over \(S\), let
\(P\) be an fppf \(G\)-torsor and take two maps \(a,d:P\to Z\) over
\(S\). A `FrameBundle` consists of an fppf \(H\)-torsor \(Q\) and a
monomorphism \(j:Q\to P\) whose image on each test scheme is exactly
the solutions of \(ax=dx\). The map \(j\) intertwines the action of
\(H\) on \(Q\) with the action through \(k\) on \(P\).

`OrbitFrameTorsorStatement` assumes \(H\) is smooth and the equation
has a solution on some flat surjective locally finitely presented
scheme over \(S\). On every test the solutions must be stable under
the action through \(k\), and for any two solutions there must be a
unique element of \(H\) carrying the first to the second. The statement
asserts that a `FrameBundle` exists with \(Q\) smooth over \(S\).
