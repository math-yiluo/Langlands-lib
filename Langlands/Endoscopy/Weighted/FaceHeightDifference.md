# Height differences at a face and at a chamber

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809, decomposes the weight
\(v^G_M(\tilde\psi(g')\nu_F x)\) as a sum over the faces \(Q\in\mathcal F(M)\) of
products whose second factor is \(u^G_Q\) (his §4.7) evaluated at
\(H_Q(\tilde\psi(g')\nu_F x)-\psi(H'_{Q'}(g'))_L\), where \(L\) is the Levi
component of \(Q\). He then integrates this factor over the compact open
subgroup \(G_{d,v}\) (integral (15)).

In the Library the decomposition is `splitDescentWeight` (module
`WeightSplitDescent`), and `CentralizerChambers.weight_vertex_map_mul`
identifies it with the weight of the local vertices. There the factor of a face
`Q` is `splittingFunction R' b Q (faceHeight R' b K Q)`, where `K` is the family
of coordinate vectors in \(b=\mathfrak a_M\) of the height differences of the
chamber pairs `(P, P')`, and `faceHeight` evaluates `K` at a chosen chamber
`P ⊇ Q`. This module shows that this factor is a function of the height
difference of the face pair `(Q, Q')`, and evaluates its integral over a
compact open subgroup with `ParabolicPair.integral_heightDifference` (module
`HeightDifferenceIntegral`).

## Euclidean part

- `splittingFunction_eq_of_sub_mem_orthogonal`: if `X - Y` is orthogonal to
  `faceSpace R a Q` (\(\mathfrak a_Q\)), then
  `splittingFunction R a Q X = splittingFunction R a Q Y`. So \(u_Q(X)\)
  depends only on the projection of \(X\) to \(\mathfrak a_Q\), as in
  Waldspurger, where \(u_Q\) is a function on \(\mathfrak a_Q\). Proof:
  `splittingFunction` is the limit at `0` of Arthur's `dPrime`, and `X` enters
  `dPrime` only through `famRestrict` at the faces `Q' ⊆ Q`. There it appears as
  \(\Lambda(\mathrm{pr}_{\mathfrak a_{Q'}}X)\). Since
  \(\mathfrak a_{Q'}\subseteq\mathfrak a_Q\) (`faceSpace_mono`), the orthogonal
  complement of \(\mathfrak a_Q\) lies in that of \(\mathfrak a_{Q'}\), and so
  the projections of `X` and `Y` to \(\mathfrak a_{Q'}\) agree.

## Heights of nested parabolics

- `LocalParabolic.height_eq_zero_of_mem`: the height of a point of the integral
  model is zero (`LocalParabolic.height_eq` with the trivial parabolic factor).

- `ParabolicPair.height_eq_comp_of_id`: let `D : ParabolicPair B B (𝟙 G) j j'`
  be a parabolic pair over the identity of `G`, that is, parabolics
  \(Q'\subseteq Q\) of `G` with Levi components \(L'\subseteq L\). Assume
  `HeightDifferenceInvariantStatement` and that `G` is connected reductive.
  Then `D.Q.height g = (D.Q'.height g).comp (characterRestrict D.levi)`: the
  height relative to \(Q\) is the height relative to \(Q'\) restricted to the
  rational characters of \(L\). Proof: write \(g=c\,k\) with \(c\in Q'(F)\)
  and \(k\) in the integral model (the covering of `D.Q'`). Invariance of the
  height difference under \(c\) reduces the claim to the point \(k\), where
  both heights vanish.

- `ParabolicPair.heightDifference_eq_comp`: let `D` be a face pair
  (\(Q\subseteq G\), \(Q'\subseteq G'\), Levis \(L\), \(L'\)) and `P` a chamber
  pair (Levis \(M\), \(M'\)) for the same `ψ`. Let `f : M ⟶ L` and
  `f' : M' ⟶ L'` be Levi maps forming a commutative square with the Levi maps
  of the pairs, and assume the heights restrict (`hQ`, `hQ'`, as supplied by
  `height_eq_comp_of_id` for \(P\subseteq Q\) and \(P'\subseteq Q'\)). Then
  `D.heightDifference g' h = (P.heightDifference g' h).comp (characterRestrict f)`.
  The proof rewrites with `characterRestrict_comp`.

## The factor `u_Q` on the heights of the Levi of a face

`faceSplitting R b Q f coord H`, for a height `H` of the Levi `L` of the face, is
`splittingFunction R b Q (coord H')` for a height `H'` of `M` whose restriction
along `f` is `H`, and `0` if there is none. Here `coord` is a linear coordinate
map from heights of `M` to `b`. Assume heights of `M` that vanish on the
rational characters of `L` have coordinates orthogonal to `faceSpace R b Q`
(hypothesis `hcoord`; under the usual identification
\(\mathfrak a_Q=\mathrm{Hom}(X^*(L),\mathbb R)\subseteq\mathfrak a_M\) this is
the statement that such heights lie in \(\mathfrak a_Q^\perp\)). Then
`faceSplitting_comp` gives
`faceSplitting R b Q f coord (H.comp (characterRestrict f)) = splittingFunction R b Q (coord H)`,
by the Euclidean part. So `faceSplitting` is Waldspurger's \(u^G_Q\) written on
the heights of \(L\).

## Integrals

- `ParabolicPair.integral_splittingFunction`: the hypotheses are those of
  `heightDifference_eq_comp` and `faceSplitting_comp`, together with
  `HeightDifferenceInvariantStatement`, `G'` connected reductive, a compact
  open subgroup `K`, `c ∈ D.Q'.P(F)`, and \(\psi(g')s=t s x_1\) with
  \(x_1\in K\). Then the integral over `K` of
  `splittingFunction R b Q (coord (P.heightDifference (c g') (s x)))` equals
  `(groupHaar B).real K • D.heightCharacter K (t * s) (faceSplitting R b Q f coord) (D.Q'.height g')`.
  This is the evaluation of (15) as \(\chi(H'_{Q'}(n'_F y'))\) on p. 1809, for
  the face \(Q\). The proof turns the integrand into `faceSplitting` of the
  face height difference and applies `ParabolicPair.integral_heightDifference`
  to `D`.

- `CentralizerChambers.faceChamber C hQ` is the ambient chamber
  \(P\supseteq Q\) at which `faceHeight` evaluates. By
  `CentralizerChambers.faceHeight_differenceHeight`, the value of
  `faceHeight R' b (C.differenceHeight g' y) Q` is
  `C.coord ((C.pair (C.faceChamber hQ)).heightDifference g' y)`.

- `CentralizerChambers.integral_faceHeight`: the same evaluation stated for the
  integrand `splittingFunction R' b Q (faceHeight R' b (C.differenceHeight (c g') (s x)) Q)`,
  which is the factor of the face `Q` in `splitDescentWeight` at
  `(C.centralizerHeight (c g'), C.differenceHeight (c g') (s x))`. It takes a
  parabolic pair `D` for the face whose heights restrict from those of the pair
  of `faceChamber`, with Levi maps commuting with `C.levi`.

## Scope

The file assumes `HeightDifferenceInvariantStatement` and does not prove it.
It constructs neither the face pairs `D`, nor the maps `f`, `f'`, nor the
point \(x_1\). The coordinate condition `hcoord` and the relation
\(\psi(g')s=ts x_1\) are hypotheses.
