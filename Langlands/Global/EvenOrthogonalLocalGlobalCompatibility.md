# A packet at the distinguished place for even special orthogonal groups

In `Langlands.Global.EvenOrthogonalGroupScheme`,
`IsLocalGlobalCompatible F du eta cGL L eL N` relates the packet system
`L` to the localizations of discrete automorphic representations with a
generic global parameter. The group at the distinguished place is the
special orthogonal group of a space of dimension \(2m+2\) with the given
discriminant class `du`. The packet convention uses the full orthogonal
group. Restriction to the special orthogonal group is therefore part of
the condition.

## Identifying the groups

`PacketPointIdentifications F du eta L` is the type of families of
topological group isomorphisms `eL m ψ`. For every `m` and every parameter
class `ψ` of `evenIndex m eta`, the source is the distinguished subgroup
`identity.toSubgroup` of the group at the corresponding packet key. The
target is `EvenOrthogonal.MatrixModel.points m du`.

The compatibility condition depends on these identifications. A packet
table alone does not determine how to compare its models with the action
at a specified completion of a number field. The definition gives a
hypothesis on the fixed data `cGL`, `L` and `eL`. It neither asserts that
all such data satisfy it nor establishes that `cGL` realizes the general
linear correspondence.

## The localization condition

Assume `IsDiscriminantCharacter F du eta`. The condition ranges over the
indices of degree strictly below `N`. For `m = 0` it requires `du.val`
to be nonsquare, so that the binary torus is nonsplit. Fix the following
data.

* Let `π` be irreducible and square integrable modulo the center with
  respect to the given quotient Haar measure.
* Take a number field `K`, a finite place `u`, a bicontinuous field
  isomorphism `eu` from `F` to \(K_u\), and \(d\in K^\times\) with
  \(d=\mathrm{eu}(\mathrm{du}\,a^2)\) in the completion. This allows
  a change of scale on the binary plane. The family `Kf` is special
  maximal compact away from `u` and equals the matrix integral subgroup
  outside a finite set.
* Use the split central torus and quotient measure in
  `IsDiscreteGlobalization`. The discrete summand `P` of the quotient
  \(L^2\) space for `evenSO K m d` contains `π` at `u` by the nonzero
  intertwiner `Tu`.
* Suppose `IsGenericGlobalParameter` holds for `P` and the distinct
  cuspidal summands `Pc j` of degrees `Nj j` summing to \(2m+2\).
  This includes spherical matching at the finite places away from `u`
  where the discriminant character is unramified, and a Weil parameter
  comparison where it is ramified. At `u` take any irreducible admissible
  `σ j` of \(\mathrm{GL}_{N_j}(F)\) with a nonzero linear map `Tj j`
  into `Pc j` intertwining the action through `eu`.

There must be a class `ψ` at the specified index with both properties below.

1. `RepresentsIdentityOccurrence` gives a nonzero intertwiner from `π`
   transported by `eL m ψ` into the restriction of the model of a packet
   occurrence. This formulation does not choose an extension of `π` to
   the full group.
2. `RepresentsTemperedParameter` gives a tempered Arthur representative
   with restriction `φ` at Arthur coordinate one. On the common Weil
   group `ClassicalReflection.Tower.base F` its form is `φ₀`, so that
   `φ (w,x)` is `φ₀ (baseWeilEquiv F (CoTempered.ground _ w), x)` on
   underlying homomorphisms. For each `j`, `IsGLParameterOf` relates
   `ρ j` to `σ j` via `cGL` using positivity of `Nj j`. A single
   reindexing `eσ` of the disjoint union of the blocks and a single
   \(A\in\mathrm{GL}_{2m+2}(\mathbb C)\) satisfy
   \[
      A\varphi_0(t)A^{-1} =
      \operatorname{reindex}_{e_\sigma}
          \bigl(\operatorname{diag}_j \rho_j(t)\bigr)
   \]
   for all \(t\) in the product of the Weil group and the Deligne
   \(\mathrm{SL}_2\). Thus the comparison is simultaneous on the whole
   parameter.

## Origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §1.5, Theorem 1.5.1 (p. 42), (1.5.3)
(p. 45) and Theorem 1.5.2 (p. 46), describes the local packets, the
global packet assembled from them and the decomposition of the discrete
spectrum. In §2.3, pp. 84–85, the smaller group in the proof of
Proposition 2.3.1 has degree below \(N\). The definition isolates the
consequence at the place `u` of Lemma 2.3.2.

Indeed, for Arthur's packets the standard image of the discrete
parameter agrees almost everywhere with that of `P`. The comparison
away from `u` identifies this image with the isobaric sum of the `Pc j`
by strong multiplicity one for general linear groups (Jacquet–Shalika).
The parameter is therefore generic and its standard localization at `u`
is the sum of the local parameters of the `σ j`. The global packet
condition supplies the local occurrence up to orthogonal conjugacy.
Square integrability modulo the center gives a tempered constituent,
whereas a nontempered generic localization has no tempered constituent.
This explains the tempered restriction in the definition. No assertion
about archimedean components or a proof of the global classification
is included here.
