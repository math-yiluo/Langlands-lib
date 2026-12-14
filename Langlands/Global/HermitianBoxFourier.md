# Fourier transforms of Hermitian lattice box tests

`realFrameFourier` uses the positive sign for the polar trace pairing on the real frame space. For a finite dimensional simple rational algebra and an invertible symmetric coefficient, `exists_realFrameFourier_schwartz` gives a Schwartz function representing this transform for any real additive Haar measure. Indeed `frameTracePolar_dual_basis` proves triviality of the right kernel by reading off all dual coordinates. Symmetry and `SchwartzBruhatProof.exists_pairingFourier_inversion` then give the result.

For a full lattice box, `exists_frameFourier_box` computes the transform of a Schwartz function times the box indicator. Its finite factor is the indicator of `finiteFrameAnnihilator`. The real factor is the real transform multiplied by the finite volume of the original box, using a product decomposition of `frameHaar`.

* A finite translation inside the box preserves the test. By `fourier_shiftedFrameTest`, at a nonzero transform value every such translation has trivial character. This proves vanishing outside the annihilator.
* On the annihilator the finite character drops out of the integrand, so `integral_prod_mul` gives the formula.

The original test is continuous by clopenness. Its transform is continuous by dominated convergence, using integrability from `isFrameRowTest_of_box`. The annihilator bound `exists_frameBox_annihilator_bound` supplies a full box containing the finite support, proving `isFrameFourierBox`.

Under the further assumptions that the involution is of the second kind and that every nonzero algebra element is invertible, `hasCompactOpenPhaseSums` now follows by `hasCompactOpenPhaseSums_of_boxes`. This yields absolute phase convergence for compactly supported real Schwartz factors paired with arbitrary compact open finite indicators.
