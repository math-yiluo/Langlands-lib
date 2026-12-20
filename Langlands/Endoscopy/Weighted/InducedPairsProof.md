# The paired Lie comparisons on the common set of elliptic parameters: proof

`Langlands.Endoscopy.Weighted.inducedPairs` proves
[`InducedPairsStatement`](InducedPairs.md), the comparison of the two
expansions in J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §6.3, pp. 163–173, with the ratio of coefficients corrected as in §1
of the author's errata. The proof is an assembly. It performs no index or
character calculation of its own: each step applies one of the three lemmas
`InducedPair.corresponds`, `InducedPair.inputs` and `InducedPair.compare` of
[`InducedPairs`](InducedPairs.md), or a result of the Library proved in
another module.

## The conditional assembly

The theorem `inducedPairs_of` derives `InducedPairsStatement` from three
hypotheses:

* `ProjectedToralPairStatement` of [`ProjectedToralPair`](ProjectedToralPair.md),
  in the universe of the local field \(F\);
* `PlacedDescentCoefficientStatement c` of
  [`PlacedDescentCoefficient`](PlacedDescentCoefficient.md) for every
  `DescentCorootData` \(c\) whose finite group \(\Gamma\) lies in `Type`;
* `EllipticCenterGeometryStatement D K B Γ E Λ` of
  [`EllipticCenterGeometry`](EllipticCenterGeometry.md) for all data in the
  universes of the statement.

It also uses two theorems already proved in the Library: `commonDescent`
([`CommonDescentProof`](CommonDescentProof.md)) and `descentCoefficient`
([`DescentCoefficientProof`](DescentCoefficientProof.md)).

Fix the elliptic diagram \(X\), the geometry \(C\) satisfying
`LeviCentralizerSpaces X C.a`, the field \(F\) of characteristic zero, the
quotient \(\pi\), the induced pairs \(I_x\), the values \(S_x\), the two
families \(s_I\), \(s_J\) and the three hypotheses at every common index:
the barred evaluation \(s_I(e_I x)=S_{x,2}(b_{x,2})\), the epsilon evaluation
\(s_J(e_J x)=S_{x,1}(b_{x,1})\), and the paired regular identity of \(I_x\).

1. *Fixed centre diagrams.* `EllipticCenterGeometryStatement` applied to
   \(X\) and \(C\) gives `X.Compatible`, `X.CenterProduct` and a family
   \(P\) of fixed centre diagrams with `C.Realizes x (P x)` for every
   \(x\) in `X.Common`.
2. *The two expansions.* `commonDescent` at \(X\), with the centres
   \(Z=\) `C.Z`, the family \(P\) and the field `centers` of each
   realization, gives for every \(x\) the nonvanishing of the barred ambient
   index `(P x).barL.relIndex (P x).barLs` and of the fibre index
   `(P x).fiberIndex`, and the two expansions
   \[
   \textstyle\sum_I = \sum_{x} c_I^{P_x}(d_I(\bar L_x))\, s_I(e_I x),\qquad
   \sum_J = \sum_{x} c_J^{P_x}(d_I(\bar L_x))\, s_J(e_J x)
   \]
   of `barredDescentSum X.barred X.dI sI` and
   `epsilonDescentSum X.twisted X.Epsilon X.dJ C.Z sJ`.
3. *Correspondence.* `InducedPair.corresponds` with
   `ProjectedToralPairStatement` gives \(j_x b_{x,1}=b_{x,2}\) for every
   \(x\). This is the first conclusion.
4. *Corrected ratio and the weighted terms.* At each \(x\),
   `InducedPair.inputs` applied to `PlacedDescentCoefficientStatement` for
   the coroot data `(I x).coroots`, to the realization of \(P_x\) and to the
   two nonzero indices of step 2 gives `DescentCoefficientInputs` at the
   Jacobian \(d_I(\bar L_x)\). `InducedPair.compare` receives these inputs,
   `descentCoefficient` for every simple coroot matching of the Levi pair, the
   values \(S_x\), the correspondence of step 3 and the paired regular
   identity. It returns `CorrectedRatio (P x)`, that is
   \(c_J\ne 0\) and \(c_I/c_J=[S_1^{\rm lat}:S_2^{\rm lat}]^{-1}=c\), and the
   equality \(c_I\,S_{x,2}(b_{x,2})=c_J\,S_{x,1}(b_{x,1})\). Rewriting with the
   two evaluation hypotheses turns the latter into
   \(c_I\,s_I(e_I x)=c_J\,s_J(e_J x)\). Together with the realization this is
   the second conclusion, witnessed by the family \(P\).
5. *Sums.* After rewriting both descent sums by the expansions of step 2,
   the two sums over `X.Common` agree term by term by step 4.

## The theorem

`inducedPairs` applies `inducedPairs_of` to `projectedToralPair`
([`ProjectedToralPairProof`](ProjectedToralPairProof.md)), the proof of
`ProjectedToralPairStatement`; to `placedDescentCoefficient`
([`PlacedDescentCoefficientProof`](PlacedDescentCoefficientProof.md)), the
proof of `PlacedDescentCoefficientStatement`; and to `ellipticCenterGeometry`
([`EllipticCenterGeometryProof`](EllipticCenterGeometryProof.md)), the proof
of `EllipticCenterGeometryStatement`. Its only axioms are `propext`,
`Classical.choice` and `Quot.sound`.
