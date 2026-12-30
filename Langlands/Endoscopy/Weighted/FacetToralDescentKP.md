# Rational toral descent from two depth-zero comparisons

This is an internal reduction of `FacetToralDescentStatement` from
`FacetToralApartment`. It separates the problem of locating a translated
filtration in a tame building from that of comparing the chart torus
with an apartment. The two comparisons are hypotheses of the reduction.

Write \(M\) for the chart, \(F\) for its ground field and \(\Omega\) for
the separable closure. For a finite tame Galois extension \(l/F\) and an
embedding \(j:l\to\Omega\), `ToralDescent.geometric` sends a generic Lie
vector over \(l\) to the Lie algebra over \(\Omega\). It first identifies
the generic vector with an infinitesimal point, then uses base change to
view this point on the original group and extends coefficients along \(j\).
`ToralDescent.atZero` takes the depth-zero Moy–Prasad Lie lattice at a
point of the reduced building over \(l\), using `kpAdjointCompatible` for
the given valid building assignment with unramified descent.

## Comparisons

Both statements assume the Waldspurger characteristic and rank bounds
and a normalized chart realizing a transport.

* `FacetTameOrbitLatticeStatement` starts with a tame position \(v\)
  and a geometric element \(a\). Let \(L_d\) be the inverse image under
  \(\operatorname{Ad}(a)\) of the split bound at \(v\) and depth \(d\).
  Assume Galois stability at all rational depths and a tame presentation
  of these bounds as in `Chart.HasTamePresentation`. For each such
  building assignment the statement asks for a finite tame Galois
  extension and an embedding over which the chart is rational. For each
  compatible Galois action there must be a fixed building point \(y\)
  over that extension with the geometric image of its depth-zero lattice
  contained in \(L_0\). The element \(a\) need not be defined over \(l\).
* `FacetTameToralLatticeStatement` assumes `M.MaxApartment`. Given such
  an extension, chart rationality, action and tame descent embedding
  \(\iota\), take a point \(x\) of the distinguished ground-field
  apartment. There must be a single \(m\in M.G(F)\) such that for every
  integral cocharacter \(\mu\), the vector
  \(\operatorname{Ad}(m^{-1})d\mu\) is the geometric image of a vector
  of the depth-zero lattice at \(\iota(x)\). Here \(d\mu\) is chart
  expansion of the integer functional on the character lattice after
  extending its values to \(\Omega\), with all root coordinates zero.

## Proof of the implication

`facetToralDescentKP` proves `FacetToralDescentKPStatement`. Choose an
assignment by `bruhatTitsCompletionCertificate`. Apply the first comparison
and `galoisBuildingAction` to obtain \(y\). By the range formula of
`tameBuildingDescent`, this point comes from the ground-field building.
Write its preimage as \(g\cdot x\) for \(g\in M.G(F)\) and \(x\) in the
distinguished apartment. The second comparison gives \(m\) at \(x\).

For each \(\mu\), move the resulting lattice vector by the extension of
\(g\) to \(l\). Equivariance of the embedding and `adjoint_mem` put this
vector in the lattice at \(y\). The lemma `rational_point` identifies the
extended section in coefficient coordinates, so naturality of the adjoint
action gives `geometric_adjoint`. Thus the new vector has geometric image
\(\operatorname{Ad}(g m^{-1})d\mu\), which belongs to \(L_0\).

Finally `integral_span` expands any integral toral vector in the dual of
a finite integral basis of the character lattice. Its coefficients have
nonnegative valuation. Linearity and closure of the split bound under
integral scalar multiplication and finite sums extend the containment
to all these vectors. The required rational element is \(m g^{-1}\).
