# Signs at adjacent chambers

Let \(i:S\to G\) be a maximal split torus of a connected reductive group,
with a real apartment \(B\) mapping linearly to the real cocharacter
space of \(S\) by \(f\). For a character \(\alpha\), `apartmentRoot f α`
is the vector representing \(y\mapsto\alpha(f(y))\) under the chosen
inner product. It respects negation, and `apartmentRoot_eq` identifies
any other choice with the same evaluation property. `ApartmentRootImage`
means that \(R\) is the image of the relative roots under this map.
`RealizesRootSet i f P ξ` says that a relative root is positive on
\(\xi\) exactly when its vector belongs to \(P\).

Consider two chambers \(P,Q\) on a subspace \(a\) for the root set
\(R\), and cocharacters \(\xi,\psi,\zeta\) realizing \(P,Q,P\cap Q\)
respectively. `ApartmentRootImage.signs` proves `WallRootSigns i ξ ψ ζ`.
The relative roots are closed under negation. A root negative on \(\zeta\)
is therefore negative on both chamber directions. A root positive on
\(\psi\) but zero on \(\zeta\) has vector in \(Q\) and outside \(P\).
Its projection to \(a\) is nonzero by positivity in \(Q\), so regularity
in \(P\) puts the negative of the vector in \(P\).

Suppose now that the chambers are adjacent along \(v\) pointing into
\(P\), and \(R\) is the apartment root image. For the represented
centralizer \(H\) of \(\zeta\), with torus map \(s\) factoring \(i\),
`ApartmentRootImage.eval_neg` proves that the sum of Lie weights of
\(H\) negative on \(\xi\), counted with multiplicity, evaluates strictly
negatively at \(f(v)\).

Indeed, a vector in \(P\setminus Q\) projects to a multiple of \(v\)
by adjacency. This multiple is positive by evaluation inside \(P\).
The roots of \(H\) are exactly the relative roots zero on \(\zeta\).
For such a root negative on \(\xi\), its opposite maps to
\(P\setminus Q\), giving the desired sign. There is at least one
such root. A vector in \(P\) projecting to the simple root \(v\)
lies outside \(Q\), since \(-v\) is simple for \(Q\). Lift it to a
relative root and take the opposite. This supplies the strict witness
in `WallDeterminant.eval_neg`.
