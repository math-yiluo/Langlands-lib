# Successive split corrections in the lifted compact picture

`CoverMinimalHolomorphicSplitData.residual` is the ordered product of the error maps \(1-T_{\nu,j}\) for the split approximate identities \(T_{\nu,j}\) at integer split times \(j\). It acts linearly on smooth compact sections.

`exists_norm_residual_le` applies the successive correction estimate to the increasing compact left seminorms. The error maps are uniformly bounded in each seminorm. With a loss of one derivative, their norms decrease geometrically in \(j\). The supremum norm is the zeroth seminorm, so the residual in supremum norm decays at any prescribed geometric rate, controlled by a higher seminorm of the input.

The compact restrictions of the residuals are holomorphic in the parameter for each input and jointly continuous in the parameter and the induced compact section. The proofs use the recurrence in the space of continuous sections and the operator-norm holomorphy of \(T_{\nu,j}\). `hasSum_split_residual` uses absolute convergence and the telescoping identity to show that summing \(T_{\nu,j}\) applied to the \(j\)-th residual recovers the input.

The recurrence is the successive correction in Bernstein–Krötz, §12.1.5, proof of Theorem 12.8. The estimates here use the left seminorms of the lifted compact picture.
