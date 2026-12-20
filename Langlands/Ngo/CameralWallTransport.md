# From a regular translate to the local inverse

Suppose the translate \(v=\xi+E_\alpha\) of a toral vector has image in
the regular open over a ring \(L\). `localLift_of_regular` obtains a
faithfully flat \(L\)-algebra \(C\) and a conjugator \(g\in G(C)\) taking
\(v\) to the section at its characteristic, by
`exists_faithfullyFlat_regular_conjugator`. This \(C\) satisfies `LocalLift`.

Indeed, consider a \(C\)-algebra \(B\) and an injection \(B\to U\) making
the discriminant invertible. By `transport` the conjugation equation also
holds in \(U\). Take \(c=-1/d\alpha(\xi)\) in \(U\), where the individual
root factor is a unit. `map_translate` identifies the image of \(v\) with
\(\operatorname{Ad}(x_\alpha(c))\xi\) using naturality of Lie points and
the root translation formula. `toral_conjugator` now uses adjoint invariance
and toral restriction of the characteristic map. Thus \(g x_\alpha(c)\)
conjugates \(\xi\) to the section at the required invariant point over
\(U\). Since \(g\) is already defined over \(B\), `canLift_of_conjugator`
applies. This argument only compares characteristics over \(U\).
