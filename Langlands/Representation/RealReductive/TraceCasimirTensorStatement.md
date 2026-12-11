# Invariance of the trace Casimir tensor

`TraceCasimirTensorStatement` uses an orthonormal basis `Y` for `lieTraceForm`
adapted to the Cartan decomposition, with signs `s` equal to `+1` on `𝔭` and `−1`
on `𝔨`. Write `aᵢ = 1 ⊗ Yᵢ` in the complexified Lie algebra and `bᵢ = sᵢ aᵢ`.
The tensor `∑ᵢ aᵢ ⊗ bᵢ` is symmetric, is killed by the diagonal adjoint action
of the complex Lie algebra, and is fixed by the diagonal adjoint action of the
maximal compact subgroup `K`.

The tensor is the inverse tensor of the invariant trace form used for the Casimir
element `casimir Y s`. The invariance supplies the hypotheses of
`EquivariantWignerStatement` for that Casimir, the vanishing argument used in
Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, §7, proof of
Proposition 12, printed p. 616.
