# Normalization strata of the twisted Kostant family

`Langlands.Ngo.Hitchin.KostantGeometricStrataStatement` combines the
construction in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.1–4.3, the geometric calculations of §§4.9–4.10 and the arguments
of §§5.2–5.6 and the opening of §6.1. This is a derived statement. It
specifies the actual section functor, regular centralizer and twisted
cameral cover to which the stratification and component calculations
apply.

## Data and construction

Start with a smooth proper geometrically connected curve \(X_0\) over
a field \(k_0\), a line bundle \(D\), a split pinned affine group in
`GoodCharacteristic`, and an identification with a reduced root datum
with finite root index and finite free character and cocharacter
lattices \(M,N\). A finite group \(\Theta\) acts on the datum preserving
the pinning base. The outer twist comes from a right étale
\(\Theta\)-torsor on \(X_0\).

The conclusion supplies a finite étale surjective frame representing
this torsor, the toral and group twists, the twisted Weyl group, a
Kostant pair with its centralizer data, and a normalized regular root
evaluation. The coefficient scheme, its regular open, the cameral cover
and the group \(J_0\) use the scalar twist by \(D\). There is a finite
type scheme \(A_0\) representing sections, with evaluation given by the
representing isomorphism. The group \(J_0\) is smooth affine and has a
smooth relative identity component \(J'_0\).

## Conclusions over the original field

The curve is projective. On the generically regular open \(R_0\) of
\(A_0\) there is a universal cameral normalization. Its parameter map
to \(R_0\) is separated, of finite type and bijective on geometric
points. The parameter scheme is also of finite type over \(k_0\).

The cameral defect \(\Delta_0\), computed with the deck action on
characters, is invariant under extension of geometric points. On every
scheme mapping to \(R_0\), its pointwise pullback has `HasDeltaLoci`.
It has finite range, closed upper levels and locally closed exact levels.
An exact level is the image of an open of the reduced closed upper
locus, with unique factorization for quasi-compact maps from reduced
tests whose values lie in that level.

There is a unique `IsAnisotropicOpen` on \(R_0\). Its defining test at
each algebraically closed field point is finiteness of the group of
components of torsors for the full regular centralizer on that curve.

## Pointed geometric strata

Take an integral surjective extension to an algebraically closed field,
a Cartesian smooth geometrically connected curve as in the statement,
and an algebraically closed characteristic-zero coefficient field.
The map of regular bases is an integral surjection in the displayed
pullback square. The pulled-back torus chart respects deck actions.
The pointwise geometric defect is the pullback of the original defect.

One universal geometric normalization works for every marking on the
geometric curve. For each marking there is a lift to the frame and a
finite frontier stratification on the pointed base with finite
surjective radicial inverse images. The same strata carry the following
data.

* `IsPointedMonodromy` gives the pair of inertia and monodromy
  subgroups of \(W\rtimes\Theta\), with its specialization order.
* `GeometricPicardQuotients` gives the neutral coinvariant and full
  component sheaves from \(N\), their geometric component presentations
  and the unique epimorphism compatible with the projections. Each
  cocharacter is realized by a global torsor on the corresponding
  pointed family. The stalks and sections locally obtained from labels
  have the stated comparisons. For **arbitrary** local torsor families,
  the comparison is conditional on `OpenEquality` for the respective
  families. `NeutralStalkComparison` also identifies the neutral stalk
  as a set with components at the original parameter.
* The value of \(\Delta_0\) on the pointed base is an antitone function
  of the stratum index. The anisotropic open restricts to the indices
  where the second subgroup fixes only zero in \(N\), with the induced
  frontier order.

These conclusions use the integral lattice criterion. They require no
degree bound on \(D\) and assert neither irreducibility of the pointed
base nor existence of a dense regular semisimple smooth-cover locus.
They concern cameral defect. Comparing it to the affine rank of a
Picard model is a separate assertion.
