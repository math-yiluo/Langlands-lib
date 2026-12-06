# Algebraicity of proper holomorphic sections

Let \(p:T\to X\) be a separated morphism of finite type between smooth complex
schemes of pure dimensions. Suppose \(X\) is integral and proper over
\(\mathbb C\). Given `CompactImmersionZariskiClosedStatement`,
`algebraicSectionOfCompactImmersion` turns a holomorphic section of \(p\) on
complex points into a section of schemes and records its agreement on points.

The argument uses the algebraicity of the image of the section, in the spirit
of Serre, *Géométrie algébrique et géométrie analytique*, §19,
Propositions 14–15. The section and its derivative are injective because
postcomposition with \(p\) is an analytic left inverse. The source of the
section is compact by properness, so the compact immersion hypothesis gives a
Zariski-closed subset \(C\) whose complex points form its image.

The identity theorem along analytic maps proves that \(C\) is irreducible.
If \(C\subseteq D\cup E\) for two closed subsets and \(C\) contains a point
outside \(E\), the Jacobson property supplies a complex point outside \(E\).
The preimage of \(E^{\mathrm c}\) contains a nonempty analytic open set mapping
to \(D\). The identity theorem extends the inclusion to all complex points of
the connected source. These points have dense image in \(C\).

Lean equips \(C\) with its reduced induced subscheme structure. Its projection
to \(X\) is bijective on rational points, since the inclusion is a closed
immersion and the points of \(C\) are the image of a section. Both schemes are
integral, and smoothness gives normal stalks on \(X\). The rational-point
isomorphism criterion in `RationalPointBirationalIso` gives the inverse of the
projection. Composing with the inclusion into \(T\) gives the desired section.
