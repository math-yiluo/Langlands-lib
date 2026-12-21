# The face sum of the weight after a Levi translation

The module `WeightFaceIntegral` evaluates the integral over a compact open
subgroup \(K\) of the weight at \(\psi(g')sx\):
`CentralizerChambers.integral_weight_vertex_eq_sum_heightCharacter` gives
\[
\int_K v^G_M(\psi(g')sx)\,dx=\operatorname{mes}(K)\sum_{Q\in\mathcal F(M)}
\sum_{S'}d^Q_{M'}(M,S')\,v^{S'}_{M'}(g')\,\chi_Q\bigl(H_{Q'}(h_Q)\bigr),
\]
where \(\chi_Q\) is `ParabolicPair.heightCharacter` of the face at the
translate \(t_Q s\) and \(\psi(h_Q)s=t_Qsk_Q\) with \(k_Q\in K\). This is
Waldspurger's evaluation of the integrals (15) through the function \(\chi\)
(Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809).

To compare two fields one wants \(\chi_Q\) at translates whose heights
are comparable. Then all ambient heights are measured from a fixed origin
\(H_M(l_0)\), \(l_0\in M(F)\). This module proves the face sum in that form.
The weight is the volume of the convex hull of the points \(-H_P(g)\), and
left translation by \(m\in M(F)\) moves every \(H_P\) by the same vector
\(H_M(m)\). So the weight at \(\psi(g')sx\) equals the weight at
\(l_0^{-1}\psi(g')sx\), and the face sum for the translated point has
\(\chi_Q\) at \(l_0^{-1}t_Qs\). The module names this function
`FacePair.offsetCharacter`.

## Notation

As in `WeightFaceIntegral`: `C : CentralizerChambers B B' ψ i i' R' R b a`
is chamber data for the ambient group `G` with Levi `i : M ⟶ G` and for the
centralizer `G'` with Levi `M'`. For a face `Q` of `(R', b)`,
`D : C.FacePair Q` is the parabolic pair `D.pair` of the face with Levi
components `D.L ⊇ M` and `D.L' ⊇ M'` and inclusion `D.levi : M ⟶ D.L`.
`valuationHeight M m` is \(H_M(m)\) and `rationalPoints.map i` is the
inclusion \(M(F)\to G(F)\).

## Contents

- `LocalParabolics.weight_vertex_mul`: for local parabolics `D` with Levi
  `i`, a linear map `π`, an additive Haar measure `dv`, `m : rationalPoints M`
  and `g : rationalPoints G`,
  `arthurWeight dv (D.vertex π (rationalPoints.map i m * g)) =
  arthurWeight dv (D.vertex π g)`. By `LocalParabolics.vertex_mul` (module
  `LocalVertices`) every vertex moves by `π (-valuationHeight M m)`, and
  `weightTransport` with scale `1` gives the equality.

- `ParabolicPair.heightCharacter_congr`: if
  `E.Q.height (m * x) = E.Q.height (m' * x)` for all `x`, then
  `E.heightCharacter K m u H' = E.heightCharacter K m' u H'`. The function
  \(\chi\) at `m` only sees the heights \(H_Q(mx)\).

- `ParabolicPair.height_map_parabolic_mul`: assuming
  `HeightDifferenceInvariantStatement` and that `G'` is connected reductive,
  for `c : rationalPoints E.Q'.P` and every `z`,
  `E.Q.height (ψ(c) * z) = E.Q.height z + δ`, with
  `δ = (E.Q'.height c)∘res - (E.Q'.height 1)∘res` (here `ψ(c)` stands for
  `rationalPoints.map ψ (rationalPoints.map E.Q'.p c)` and `res` for
  `characterRestrict E.levi`). This is the invariance of the height
  difference at `g' = 1`.

- `CentralizerChambers.ambientHeight_map_mul_of_mem`: at a chamber `P` of
  `(R', b)`,
  `C.ambientHeight (rationalPoints.map i m * g) P =
  C.coord (valuationHeight M m) + C.ambientHeight g P`, by
  `LocalParabolic.height_mul`.

- `CentralizerChambers.isPositiveOrthogonalSet_ambientHeight_map_mul`: if
  `-C.ambientHeight g` is a positive orthogonal set, so is
  `-C.ambientHeight (rationalPoints.map i m * g)`. The condition involves
  only differences of values at chambers, and these do not change.

- `CentralizerChambers.FacePair.height_map_mul`: for the parabolic of a
  face, `D.pair.Q.height (rationalPoints.map i m * z) =
  (valuationHeight M m).comp (characterRestrict D.levi) + D.pair.Q.height z`.
  The field `D.height` writes the height for `Q` as the height for the chamber
  `C.faceChamber D.chamber` restricted to the characters of `D.L`. That
  chamber parabolic has Levi `i`, so `LocalParabolic.height_mul` applies.

- `CentralizerChambers.FacePair.heightCharacter_map_mul`: a left translation
  by `m ∈ M(F)` in the argument of \(\chi\) is a translation of the argument
  of `u`:
  `D.pair.heightCharacter K (rationalPoints.map i m * y) u H' =
  D.pair.heightCharacter K y (fun H => u (H + c)) H'` with
  `c = (valuationHeight M m).comp (characterRestrict D.levi)`. The height
  masses satisfy `heightMass K (i(m) y) H = heightMass K y (H - c)`, and the
  finite sum is reindexed by `H ↦ H + c`.

- `CentralizerChambers.FacePair.offsetCharacter` (a definition): for a face
  `Q`, `D : C.FacePair Q`, a subgroup `K`, `l₀ : rationalPoints M`
  and `y : rationalPoints G`, the function \(\chi_Q\) with the heights
  measured from \(l_0\),
  ```
  D.offsetCharacter C K l₀ y H' =
    D.pair.heightCharacter K (rationalPoints.map i l₀⁻¹ * y)
      (faceSplitting R' b Q D.levi C.coord) H'
  ```
  for `H' : rationalCharacters D.L' →+ ℝ`: the function `heightCharacter` of
  the face pair at \(l_0^{-1}y\), with the splitting function of the face
  (`faceSplitting`, module `FaceHeightDifference`) as `u`.

- `CentralizerChambers.integral_weight_vertex_eq_sum_heightCharacter_offset`:
  the hypotheses of `integral_weight_vertex_eq_sum_heightCharacter` (the
  splitting statement at zero, the invariance of the height difference,
  `G'` connected reductive, the root and Levi data, a compact open subgroup
  `K`, positivity at `ψ(g') s x` for `x ∈ K` and at the centralizer heights
  of `g'`, transverse offsets `ξ`, face data `D Q`, factorizations
  `g' = c_Q h_Q` with `c_Q ∈ Q'(F)`, and `ψ(h_Q) s = t_Q s k_Q` with
  `k_Q ∈ K`), together with an arbitrary `l₀ : rationalPoints M`, give
  ```
  ∫ x in K, (arthurWeight volume
      (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ) =
    mes(K) • ∑ Q ∈ (faces R' b).attach,
      descentWeight … (fun S => C.centralizerHeight g' (centralizerFace R Q.1 ∪ S)) *
        (D Q).offsetCharacter C K l₀ (t Q * s) ((D Q).pair.Q'.height (h Q))
  ```
  where `mes(K)` is `(RationalLie.groupHaar B).real K`, the measure of the
  integral.

## Proof of the offset formula

Unfold `offsetCharacter`. Write \(w=l_0^{-1}\) (in \(G(F)\)) and
\(s_1=\psi(g')^{-1}w\,\psi(g')\,s\), so that
\(\psi(g')s_1x=w\,\psi(g')sx\).

1. By `LocalParabolics.weight_vertex_mul` the integrand at \(\psi(g')sx\)
   equals the integrand at \(\psi(g')s_1x\). By
   `isPositiveOrthogonalSet_ambientHeight_map_mul` the positivity hypothesis
   holds at \(\psi(g')s_1x\).
2. With \(q_Q=\psi(c_Q)\) and \(t'_Q=q_Q^{-1}wq_Qt_Qss_1^{-1}\), one has
   \(\psi(h_Q)s_1=t'_Qs_1k_Q\), because \(\psi(g')=q_Q\psi(h_Q)\) and
   \(t_Qs=\psi(h_Q)sk_Q^{-1}\). So
   `integral_weight_vertex_eq_sum_heightCharacter` applies with \(s_1\) and
   \(t'\). It gives the face sum with \(\chi_Q\) at
   \(t'_Qs_1=q_Q^{-1}wq_Qt_Qs\).
3. For each face, `heightCharacter_congr` reduces the claim to
   \(H_Q(q_Q^{-1}wq_Qt_Qsx)=H_Q(w(t_Qs)x)\). By
   `height_map_parabolic_mul`, left multiplication by \(q_Q\) adds a fixed
   vector \(\delta\) to \(H_Q\), so left multiplication by \(q_Q^{-1}\)
   subtracts it. By `FacePair.height_map_mul`, left multiplication by \(w\)
   adds a fixed vector. Both sides equal
   \(H_Q(t_Qsx)+(H_M(l_0^{-1}))|_{L}\).

## Dependencies

The theorems assume `SplittingAtZeroStatement` and
`HeightDifferenceInvariantStatement` as hypotheses where they need them,
like the results of `WeightFaceIntegral` that they use. This module does
not prove those statements.
