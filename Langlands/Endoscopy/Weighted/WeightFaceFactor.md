# The factor of a face as a function on the centralizer

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809, writes the integral over a compact open
subgroup \(K\) of the weight at \(\tilde\psi(g')\nu_Fx\) as a sum over the
faces \(Q\in\mathcal F(M)\), formula (13). The term of \(Q\) is the weight
\(\sum_{S'}d^Q_{M'}(M,S')\,v^{S'}_{M'}(g')\) times the factor
\[
  \Phi_Q(g')=\int_K u^G_Q\bigl(H_Q(\tilde\psi(g')\nu_Fx)-\psi(H'_{Q'}(g'))_L\bigr)\,dx .
\]
Formula (14) integrates the test against this sum. That step uses two
properties of \(\Phi_Q\) as a function of \(g'\). First, \(\Phi_Q\) is left
invariant under \(Q'(F)\), because the elements \(r'\) and \(u'\) of
\(Q'(F)\) drop out of (15). Second, on a cell, where
\(\tilde\psi(h)\nu_F=t\,\nu_Fk\) with \(k\in K\), it is \(\operatorname{mes}(K)\)
times Waldspurger's function \(\chi\) at the height \(H_{Q'}(h)\), by
(15)–(17). This module defines \(\Phi_Q\), with the ambient heights measured
from a fixed \(l_0\in M(F)\) as in the module `WeightFaceOffset`, and proves
these two properties.

## Notation

As in `WeightFaceIntegral` and `WeightFaceOffset`:
`C : CentralizerChambers B B' ψ i i' R' R b a` is chamber data for the
ambient group `G` with Levi `i : M ⟶ G` and for the centralizer `G'` with
Levi `M'`. For a face `Q` of `(R', b)`, `D : C.FacePair Q` is the parabolic
pair `D.pair` of the face, with Levi components `D.L ⊇ M` and `D.L' ⊇ M'`
and the inclusion `D.levi : M ⟶ D.L`. `C.differenceHeight g' y` is the
family of height differences \(H_P(\psi(g')y)-H_{P'}(g')\) over the chambers
`P` of `(R', b)`. `faceHeight R' b · Q` takes its value at the face `Q`, and
`splittingFunction R' b Q` is \(u_Q\). The measure is
`RationalLie.groupHaar B`, and `mes(K)` means
`(RationalLie.groupHaar B).real K`.

## Contents

- `CentralizerChambers.offsetFactor` (a definition): for a face `Q`, a
  subgroup `K` of `G(F)`, `l₀ : rationalPoints M`, `s : rationalPoints G`
  and `g' : rationalPoints G'`,
  ```
  C.offsetFactor Q K l₀ s g' =
    ∫ x in K, splittingFunction R' b Q
      (faceHeight R' b (C.differenceHeight g'
        ((rationalPoints.map ψ g')⁻¹ * rationalPoints.map i l₀⁻¹ *
          rationalPoints.map ψ g' * s * x)) Q)
  ```
  With \(y=\psi(g')^{-1}l_0^{-1}\psi(g')sx\) one has
  \(\psi(g')y=l_0^{-1}\psi(g')sx\). So this is \(\Phi_Q(g')\) for the point
  \(l_0^{-1}\psi(g')sx\) in place of \(\psi(g')sx\). It is the factor of the
  face `Q` in `CentralizerChambers.integral_weight_vertex_map_mul` (module
  `WeightFaceIntegral`) with `s` replaced by
  \(s_1=\psi(g')^{-1}l_0^{-1}\psi(g')s\). By
  `LocalParabolics.weight_vertex_mul` (module `WeightFaceOffset`), the weight
  at \(\psi(g')s_1x\) equals the weight at \(\psi(g')sx\).

- `CentralizerChambers.FacePair.splittingFunction_faceHeight`: for
  `D : C.FacePair Q`, `g'` and `y`,
  ```
  splittingFunction R' b Q (faceHeight R' b (C.differenceHeight g' y) Q) =
    faceSplitting R' b Q D.levi C.coord (D.pair.heightDifference g' y)
  ```
  The integrand of `offsetFactor` is the splitting function of the face
  (`faceSplitting`, module `FaceHeightDifference`) at the height difference
  of the parabolic pair of the face. The proof rewrites with
  `faceHeight_differenceHeight`, `faceSplitting_comp` (using the field
  `D.coord`) and `ParabolicPair.heightDifference_eq_comp` (using the fields
  `D.height`, `D.height'` and `D.square`).

- `CentralizerChambers.FacePair.offsetFactor_map_mul`: assume
  `HeightDifferenceInvariantStatement` and that `G'` is connected reductive.
  Then for `c : rationalPoints D.pair.Q'.P`,
  ```
  C.offsetFactor Q K l₀ s (rationalPoints.map D.pair.Q'.p c * g') =
    C.offsetFactor Q K l₀ s g'
  ```
  The factor of a face is left invariant under \(Q'(F)\).

- `CentralizerChambers.FacePair.offsetFactor_eq_offsetCharacter`: assume
  `HeightDifferenceInvariantStatement`, that `G'` is connected reductive,
  and that `K` is open and compact. If `k ∈ K` and
  `rationalPoints.map ψ h * s = t * s * k`, then
  ```
  C.offsetFactor Q K l₀ s h =
    mes(K) • D.offsetCharacter C K l₀ (t * s) (D.pair.Q'.height h)
  ```
  Here `FacePair.offsetCharacter` (module `WeightFaceOffset`) is the
  function \(\chi_Q\) with the heights measured from \(l_0\).

## Proofs

Write \(w=l_0^{-1}\), seen in \(G(F)\) through `rationalPoints.map i`.

**Invariance.** Write \(q=\psi(c)\). The two integrands agree pointwise
(`integral_congr_ae`). By `splittingFunction_faceHeight` both are
`faceSplitting` at a height difference of `D.pair`, at \((cg',y_1)\) and at
\((g',y_2)\) with \(y_1=\psi(cg')^{-1}w\,\psi(cg')sx\) and
\(y_2=\psi(g')^{-1}w\,\psi(g')sx\). By `HeightDifferenceInvariantStatement`,
the first is the height difference at \((g',y_1)\). The height difference at
\((g',y)\) is \(H_Q(\psi(g')y)\) minus a term that depends only on \(g'\), so
it remains to compare \(H_Q\) at \(\psi(g')y_1\) and \(\psi(g')y_2\). Put
\(Z=\psi(g')sx\). These points are \(q^{-1}wqZ\) and \(wZ\). By `ParabolicPair.height_map_parabolic_mul`,
left multiplication by \(q\) adds a fixed vector \(\delta\) to \(H_Q\). By
`FacePair.height_map_mul`, left multiplication by \(w\) adds
\((H_M(l_0^{-1}))|_{L}\). Apply the first fact to \(q^{-1}wqZ\): then
\(H_Q(q^{-1}wqZ)+\delta=H_Q(wqZ)=(H_M(l_0^{-1}))|_L+H_Q(Z)+\delta\). This is
\(H_Q(wZ)+\delta\), so the two heights agree.

**Value on a cell.** Put \(s_1=\psi(h)^{-1}w\,\psi(h)\,s\). From
\(\psi(h)s=tsk\) one gets \(t=\psi(h)sk^{-1}s^{-1}\), and so
\(\psi(h)s_1=w(ts)s_1^{-1}\cdot s_1\cdot k\). The theorem
`CentralizerChambers.integral_faceHeight` (module `FaceHeightDifference`,
Waldspurger's (15)–(17)) applies with the element `1` of \(Q'(F)\), the
point \(h\), \(s_1\) and the translate \(w(ts)s_1^{-1}\). It evaluates the
integral as \(\operatorname{mes}(K)\) times `heightCharacter` of `D.pair`
at \(w(ts)\) and \(H_{Q'}(h)\), with `faceSplitting` as the function. By
definition that is `D.offsetCharacter C K l₀ (t * s) (D.pair.Q'.height h)`.

## Dependencies

The theorems take `HeightDifferenceInvariantStatement` (module
`LeadingHeight`) as a hypothesis where they need it, like
`integral_faceHeight` and `height_map_parabolic_mul`, which they use. This
module does not prove that statement. The definition and the theorems use
only the ambient arrangement `(R', b)`, the partner chambers of `C` and the
face data `D`. They do not use the field `CentralizerChambers.face` or an
inclusion of the root sets `R ⊆ R'`.
