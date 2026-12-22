# The face sum of the weight with the factors of the faces

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1806–1807, right after formula (13), decomposes the
weight \(v^G_M(\tilde\psi(g')\nu_Fx)\) by formula 4.7(3) as a sum over the
faces \(Q\in\mathcal F(M)\). Integrated over a compact open subgroup \(K\),
this writes the integral of the weight over \(K\) as a sum over the faces. The term of \(Q\) is a weight
attached to \(Q\) at \(g'\) times the factor \(\Phi_Q(g')\) of the face.
This module states that sum in terms of two definitions from other modules.
The weight of the face is `CentralizerChambers.restrictedWeight` (module
`WeightFaceRestriction`). The factor of the face, with the ambient heights
measured from a fixed \(l_0\in M(F)\), is `CentralizerChambers.offsetFactor`
(module `WeightFaceFactor`). The module then proves the formula.

## Notation

`C : CentralizerChambers B B' ψ i i' R' R b a` is chamber data for the
ambient group `G` with Levi `i : M ⟶ G` and for the centralizer `G'`, as in
`CentralizerChambers`. The faces `Q` run over `faces R' b`.
`C.restrictedWeight g' Q` is
`twistedWeight (leviRoots R' Q) b (fun S => C.restrictedHeight g' (Q ∪ S))`:
the twisted weight of the Levi roots of `Q` at the centralizer heights of
`g'` restricted to `M`.

## Contents

- `CentralizerChambers.offsetFaceSum` (a definition): for a subgroup `K`,
  `l₀ : rationalPoints M`, `s : rationalPoints G` and `g' : rationalPoints G'`,
  ```
  C.offsetFaceSum K l₀ s g' =
    ∑ Q ∈ faces R' b, C.restrictedWeight g' Q * C.offsetFactor Q K l₀ s g'
  ```

- `CentralizerChambers.integral_weight_vertex_eq_offsetFaceSum`: assume
  `SplittingAtZeroStatement`, `IsRootSet R'`, `IsLeviSpace R' b`, that `K` is
  open and compact, that `-C.ambientHeight (ψ(g') * (s * x))` is a positive
  orthogonal set for every `x ∈ K`, and that `-C.restrictedHeight g'` is one.
  Then for every `l₀`,
  ```
  ∫ x in K, (arthurWeight volume
      (C.ambient.vertex C.vertexMap (rationalPoints.map ψ g' * (s * x))) : ℂ) =
    C.offsetFaceSum K l₀ s g'
  ```
  Here `ψ(g')` stands for `rationalPoints.map ψ g'`, and the measure is
  `RationalLie.groupHaar B`.

## Proof

Write \(w=l_0^{-1}\), seen in \(G(F)\) through `rationalPoints.map i`, and
\(s_1=\psi(g')^{-1}w\,\psi(g')\,s\). Then \(\psi(g')s_1x=w\,\psi(g')sx\).

1. By `LocalParabolics.weight_vertex_mul` (module `WeightFaceOffset`), the
   weight at \(\psi(g')sx\) equals the weight at \(\psi(g')s_1x\). By
   `CentralizerChambers.isPositiveOrthogonalSet_ambientHeight_map_mul`, the
   positivity hypothesis also holds at \(\psi(g')s_1x\).
2. `CentralizerChambers.integral_weight_vertex_eq_sum_restrictedWeight`
   (module `WeightFaceRestriction`) at \(s_1\) writes the integral as
   \(\sum_Q\) `C.restrictedWeight g' Q` times the integral over `K` of
   \(u_Q\) at the face height of the height differences at \(s_1x\). That
   integral is `C.offsetFactor Q K l₀ s g'` by definition.

## Dependencies

The theorem takes `SplittingAtZeroStatement` as a hypothesis, like
`integral_weight_vertex_eq_sum_restrictedWeight`, which it uses. This module
does not prove that statement. It uses no hypothesis on the centralizer
roots `R` or on the field `CentralizerChambers.face`.
