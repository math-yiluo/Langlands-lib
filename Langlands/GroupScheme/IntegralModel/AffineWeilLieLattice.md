# Lie lattices under affine Weil restriction

## Contents

Let \(S\) be a finite projective \(R\)-algebra and \(H\) an affine group of
finite type over \(S\), with Weil restriction \(W=R_{S/R}(H)\).

- `AffineWeil.dualNumberPointsEquiv` identifies \(W(R[\varepsilon])\) with
  \(H(S[\varepsilon])\). It evaluates the point equivalence of the Weil
  restriction on \(R[\varepsilon]\) and then uses the canonical isomorphism
  \(S\otimes_R R[\varepsilon]\cong S[\varepsilon]\)
  (`DualNumberBaseChange.tensorEquiv`).
  `AffineWeil.reduction_dualNumberPointsEquiv` shows that reduction modulo
  \(\varepsilon\) commutes with this identification and with the point
  equivalence \(W(R)\cong H(S)\).
- `AffineWeil.dualNumberKernelEquiv` is the resulting isomorphism between
  the dual-number identity kernels of \(W\) over \(R\) and of \(H\) over
  \(S\).
- `AffineWeil.dualNumberKernelEquiv_target_unit` concerns an affine group
  \(G\) over \(R\) and the Weil unit \(G\to R_{S/R}(G_S)\). Under
  `dualNumberKernelEquiv`, the differential of the unit is extension of
  tangent coefficients from \(R\) to \(S\) (`Lie.kernelFieldExtension`).

For integral models, let \(A\to O\) be a finite projective extension of
domains with fraction fields \(F\) and \(K\). Let \(M\) be a smooth model over
\(O\) of an affine group \(G\) over \(K\), and \(P\) the restricted model
`IntegralModel.AffineWeilGeneric.model` of \(R_{K/F}(G)\) over \(A\).

- `IntegralModel.AffineWeilGeneric.dualNumberKernelEquiv_lieMap`: the
  generic identification of dual-number kernels over \(F\) and \(K\)
  commutes with the maps from integral tangent vectors of \(P\) and \(M\)
  to generic tangent vectors.
- `IntegralModel.AffineWeilGeneric.mem_lieLattice_iff_dualNumberKernelEquiv`:
  a generic tangent vector of \(R_{K/F}(G)\) lies in the Lie lattice of
  \(P\) exactly when its image under the generic identification lies in
  the Lie lattice of \(M\).

## Proof

The commuting square for the integral and generic identifications reduces
to an identity of algebra maps \(O\otimes_A A[\varepsilon]\to K[\varepsilon]\).
The two composites are compared on pure tensors through their constant and
\(\varepsilon\) coefficients (`coefficientEquiv_dualNumber`). The rest of the
proof transports points through the naturality of the Weil point
equivalence and of base change of points. Each Lie lattice is the image of
the corresponding integral kernel in the generic Lie algebra, so the square
gives the lattice membership criterion. For the unit, the differential is
computed by evaluating the unit on \(R[\varepsilon]\). Its points are the
coefficient extension along \(R[\varepsilon]\to S\otimes_R R[\varepsilon]\).
Composing with \(S\otimes_R R[\varepsilon]\to S[\varepsilon]\) gives the
coefficient map \(R[\varepsilon]\to S[\varepsilon]\).

## Source

This is the tangent form of the point comparison for affine Weil
restriction. It supplies the Weil restriction step in the comparison of
Lie lattices of fixed-point models with \(H=R_{L/K}(G_L)\), as in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 12.9.4, printed pp. 464–465 (PDF pp. 495–496), with the Lie
lattices of §13.3.1. The registered source is
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
