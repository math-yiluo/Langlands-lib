# Normalization of two opposite continuations

This is an analytic reduction of the same-Levi normalization problem in [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). It separates the calculation of the **unnormalized** Plancherel product from the proof that normalization removes poles and gives inverse isometries.

Let $w:P\to Q$ have representative $1$. Fix unitary inducing data $\sigma$, continuations $A,B$ for $w,w^{-1}$, a nonzero direction $H$, and a `WallSpectrum` $D$. The scalar functions are `D.forward` and `D.backward`. In the second function the sign change and duality are already included. Write $z=\nu(H)$, so the corresponding reverse coordinate is $w\nu(w_{\rm split}^{-1}H)=z$.

## Input to `OppositeChart.Coordinates.normalize_of_inversions`

* The chart gives the compact, radical and Levi conditions of `OppositeChart` and the two surjective, measure preserving quotient maps of `Coordinates`, with Cartan compatibility. The source measure is Haar. Both quotient measures are Borel, finite on compact sets, and satisfy the Weyl measure laws.
* The inversion roots of $w$ lie on the line of a form trace dual to $H$. This permits several root lengths.
* There is a `CommonLine` $p$ for $A,B$ with $p(z)(H)=z$. Such a line exists by `WeylLift.exists_commonLine`. On the chosen line the unnormalized operators satisfy `Plancherel` at every $a\in\mathbb C$. Thus throughout some punctured neighborhood of each $a$, the two compositions of $A(p(z))$ and the identified $B(wp(z))$ are multiplication by $D.\mathrm{density}(z)^{-1}$.

The theorem assumes this last comparison. It does not calculate the quotient measures or identify the spectrum of a particular tempered representation.

## Output and proof

`NormalizedPair` gives the two operator families on their respective full split duals. Off the imaginary wall coordinates they are the indicated scalar multiples of the saturated continuations. Above every imaginary coordinate the values are continuous on smooth induction, isometric for the compact Hilbert norms and analytic on every fixed smooth input against every continuous Hilbert test. The operators are mutually inverse above those coordinates and over all fibers above sufficiently small punctured neighborhoods of every complex coordinate. `forwardFamily` and `backwardFamily` package the two regularizations as meromorphic families. `forward_regular` and `backward_regular` give their regularity on the imaginary wall fibers.

The chart supplies opposite representatives. `height_mem_span_of_inversions` and `reverse_height_mem_span` give the two height hypotheses of `Coordinates.normalize`. Apply `curveRegularity` in each direction, transporting the reverse target with `returning`. The overlapping absolute convergence regions and the Cartan comparison of radical averages yield the adjointness along vertical lines by `Coordinates.adjoint`. The saturated families agree in fixed pictures with the curves on every fiber above punctured neighborhoods. Now `regularize_arthur` combines the spectral scalar identities, the assumed product comparison, and the adjoint bounds to remove poles and extend the inverse identities to imaginary parameters. Finally the equivalence `returningFamily` and `regularizes_returning_scaled_iff` put the reverse regularization back on the split dual of $Q$.
