# Pinned matrix coordinates for the symplectic and odd orthogonal groups

The normalization here uses the simple root vectors of AGIKMS v3 Appendix A.3 and transports them by the pinned representatives of `ArchimedeanTits`. Use `EntryFrame.volume` at the target, with `RootSpectrum.realScale a` over the reals or `RootSpectrum.complexLebesgueScale a` over the complex numbers. The latter applies to each real axis of a complex parameter. The field factors come from §1.2 as in `ArchimedeanFieldQuotient`.

For type C the simple vectors have nonzero coefficients of absolute value one. `symplecticFrame` takes the ordinary entries and pairs opposite roots by the Cartan involution. The signs of the form are units of square one. The lemma `coeff_sq` proves the same property for the Tits coefficients outside type B by separating left, reversed and middle columns. Hence `symplectic_moves`.

In type B the last simple vector is \(E_{n,n+1}-E_{n+1,n+2}\) in one-based indexing. Its pinned reflection involves a factor of two. Let \(i^*\) denote reversal and let \(q_i=2\) strictly to the right of the middle coordinate, \(q_i=1\) elsewhere. Multiply entry \((i,j)\) by
\[
 d_{ij}=q_{i^*}q_j/2.
\]
The multiplier is the same on the reflected entry \((j^*,i^*)\). The following values follow from `oddWeight_left`, `oddWeight_sum`, `oddWeight_neg_sum` and `oddWeight_short`.

| Root | Multiplier per real axis |
| --- | --- |
| \(e_i-e_j\) | \(1\) |
| \(e_i+e_j\) | \(2\) |
| \(-e_i-e_j\) | \(1/2\) |
| \(e_i\) | \(1\) |
| \(-e_i\) | \(1/2\) |

In particular the positive simple coordinates are unchanged. The orientation matters for the other coordinates. `oddFrame` uses stability of the symmetric form under weighted cubing to construct these bases without imposing Cartan symmetry.

For the pinned monomial matrix \(g e_i=c_i e_{p(i)}\), `wing_row` evaluates the explicit leading coefficient and its reciprocal on opposite columns to prove \(q_{p(i)}^2=q_i^2c_i^2\). The paired coefficients multiply to one and the permutation commutes with reversal, giving \(q_{p(i)^*}^2c_i^2=q_{i^*}^2\). Together these identities prove `odd_balanced`, hence `odd_moves`. In both types these transport lemmas discharge the entry condition in `EntryFrame.product` and `EntryFrame.transport` for the actual standard lifts. In type B they account for the change of scale even when the representative is noncompact.
