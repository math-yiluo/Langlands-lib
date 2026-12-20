# Proof of Theorem C.4.4 (1) for a Jacquet spectrum

Module `Langlands.Endoscopy.CoTempered.JacquetOddRuleProof`. The theorem `jacquetOddRule`
proves `JacquetOddRuleStatement` (module `JacquetOddRule`), the odd-multiplicity rule of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504, Theorem C.4.4 (1), for the derivative
system of a `JacquetSpectrum` with realized decompositions.

Fix `X`, a label `σ`, a pair `(ρ, d)` with `2 ≤ d`, and `m = (X.param σ).count (ρ, d)` positive
and odd with `X.system.deriv ρ d σ = none`.

1. Since `m > 0`, `(ρ, d)` is a block of `σ`, so the first hypothesis gives a realized top
   derivative `T : X.Top σ ρ d`. By `T.none_iff`, the vanishing of the derivative means
   `X.power ρ d σ m = 0`.
2. The second hypothesis then gives `P : X.OddPrevious σ ρ d`.
3. `X.prev ρ d σ` is `X.single ρ d σ (m - 1)`, which is `some P.τ` exactly when
   `X.power ρ d σ (m - 1)` is `(m - 1)!` times the label of `P.τ`
   (`JacquetSpectrum.single_eq_some_iff`). By `ECR.PreviousDerivative.odd` (for odd `m` and
   vanishing top power, the power of order `m - 1` is `(m - 1)!` times `(P.D.B)^l (P.D.r)`) and
   `P.lower`, this power is `(m - 1)! • single (X.code P.τ) 1 = single (X.code P.τ) (m - 1)!`.
4. The parameter and character conditions of `DerivativeSystem.OddRule` are `P.param` and
   `P.gen`.
