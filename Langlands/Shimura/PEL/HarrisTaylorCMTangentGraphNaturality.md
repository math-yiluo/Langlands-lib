# Naturality of the Harris graph coordinates in the coefficients

The notation is that of `HarrisTaylorCMTangentGraphComparison` and
`HarrisTaylorCMFirstOrderMarkCoefficients`. \(\kappa\) is a field over
\(\mathbb Q\) with a structure morphism
\(\operatorname{Spec}\kappa\to\operatorname{Spec}F\) (equivalently a field map
\(F\to\kappa\)) and a geometric point. \(Y\) is an
object of the pointed small-level groupoid over \(\kappa\), with
representative abelian scheme \(B_\kappa\). \(R_k=\kappa\oplus\kappa^k\) is the
split first-order test ring with square-zero ideal \(J_k\), and
\(t_\varphi\colon\operatorname{Spec}R_l\to\operatorname{Spec}R_k\) is induced by a
\(\kappa\)-linear map \(\varphi\colon\kappa^k\to\kappa^l\). The section fixes the
cover data of the graph comparison on \(B_\kappa\): a finite affine open cover
\(V\), an involution \(\beta\) of its index set compatible with inversion, and a
complement \(W\) of the finite-dimensional Hodge step
\(F^1\subseteq H^1_{\mathrm{dR}}(B_\kappa/\kappa)\). It also fixes, for every
\(k\), Poincaré tensor data at \(R_k\): a dual family, a tensor family and its
five hypotheses `Perfect`, `HodgeCompatible`, `PolarizationSwap`,
`MarkingCompatible` and `DualEndomorphismCompatible` at \(J_k\).

`cmMarkedFibreGraphEquiv` (for \(k\)) identifies the marked classes over \(Y\)
at \(R_k\) with the polarized graph parameters of the constant reference. The
module proves that for a marked representative \(X\) at \(R_k\), the pointed
pullback of \(X\) along \(t_\varphi\) can be marked so that its graph parameter
is the image of the graph parameter of \(X\) under \(\varphi\)
(`mapGraphCoefficients φ`).

## Theorems

- `cmFirstOrderHodgeStep_coefficient_span`: let \(m\) be a marking of the
  pointed pullback of \(X\) along \(t_\varphi\) whose Hodge mark, after the
  rationalized coefficient comparison `cmFirstOrderCoefficientIso`, is the
  direct scalar extension `scalarDirectMark` of the Hodge mark of \(X\). Then
  the step of the new marked class, carried by the successive-to-direct
  comparison `scalarCompPullbackH1` of \(B_\kappa\) and \(V\), is the
  \(R_l\)-span of the scalar pullback of the step of the class of \(X\).
- `cmMarkedFibreGraphEquiv_coefficient_of_span`: under this span identity,
  the graph parameter of the new class is the image under \(\varphi\) of the
  graph parameter of the class of \(X\).
- `cmFirstOrderMarkedGraphCoefficients_of_mark`: the composite of the two
  previous theorems. For a marking \(m\) as in the first theorem, the graph
  parameter of the new class is the image under \(\varphi\) of the old graph
  parameter.
- `exists_cmFirstOrderMarkedGraphCoefficients`: the pointed pullback of \(X\)
  along \(t_\varphi\) has a marking \(m\) over \(Y\) whose class has as graph
  parameter the image under \(\varphi\) of the graph parameter of the class of
  \(X\).

## Proofs

For the span identity, choose any finite affine covers \(C_X\) of \(X\) and
\(C'_X\) of its pullback. `cmMarkedFibreStepEquiv_rep` computes both steps as
the marked Hodge steps `markedHodgeF1` of the Hodge marks, with \(C_X\),
\(C'_X\) and the scalar extensions of \(V\). The hypothesis on \(m\) says that the
reduction of `cmFirstOrderCoefficientIso`, followed by the new Hodge mark, is
`scalarDirectMark` of the old one. So `markedHodgeF1_eq_of_trans` of
`PolarizedWeilMarkedScalarCoherence` replaces the new marked step by the step
of `scalarDirectMark`, computed with the scalar extension of \(C_X\). Then
`markedHodgeF1_scalar_direct` of `ArtinianMarkedHodgeReference` identifies its
image under `scalarCompPullbackH1` with the span of the scalar pullback of the
old marked step.

For the graph identity, `cmMarkedFibreGraphEquiv_val` writes both graph
parameters as `constantHodgeGraphEquiv` of the underlying complemented lifts.
`constantHodgeGraphEquiv_scalar` of `ArtinianConstantHodgeGraphComparison`
says that a lift identified with the scalar span of a given step has the
coefficient image of its graph parameter.

The final theorem takes the marking \(m\) of
`exists_cmFirstOrderHodgeMark_coefficient` and applies the composite theorem,
with the finite affine covers `finiteAffineCover` of the two quasi-compact
abelian schemes. It needs no hypothesis on the automorphisms of \(Y\). When
\(Y\) has no nontrivial automorphisms, any two markings of the pullback are
equal, so the identity holds for every marking; `HarrisTaylorCMMarkedTangentForms`
uses it in this form.

## Sources

The marked fibres follow the small-level moduli classes of Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, §III.1,
printed pp. 90–91 (PDF pp. 98–99). The Hodge steps of first-order lifts are
those of the deformation criterion of Lan, *Arithmetic compactifications of
PEL-type Shimura varieties*, 14 March 2021 revision, Propositions 2.1.6.8 and
2.1.6.9, printed p. 136 (PDF p. 164), and Corollary 2.2.4.8, printed
pp. 157–158 (PDF pp. 185–186).
