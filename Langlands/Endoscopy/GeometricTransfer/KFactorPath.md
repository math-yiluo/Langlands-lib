# The relative transfer factor on a positive ray

This is a derived estimate for the real inversion argument in Mœglin–Waldspurger, volume I, §§2.2–4, 4.13 and 5.7–9. It uses the relative factor convention of `KRealCycles` and the logarithmic variation of `KRelativeFlow`.

For a function $\delta$ of a real parameter, `RealRoot.FactorPath` supplies an arc of relative cycles, a path $p(t)$ tending to zero as $t\to 0^+$, and fixed reference data. On this germ it requires

$$\delta(t)=c\,\operatorname{orient}_s\big((\Delta_{II}(r_t)/\Delta_{II}(r_*))\,\langle A(p(t))\rangle^{-1}\big),$$

where the orientation either preserves or inverts its argument. Every character in the moving product is assumed unitary. The orbit sets may vary. `Branch.unitaryRoots` verifies the character hypothesis for the angular data of `KRootTerms`.

`FactorPath.bound` proves eventual boundedness of the inverse. Taking norms removes the moving root product by multiplicativity. The inverse of the resulting function of the arc coordinate is continuous by smoothness of the pairing and of its inverse. The norm at the origin plus one thus bounds the inverse on the positive germ. This proof needs no continuity statement for the moving roots.

For `KDiagram.MatrixRay.ofPaths`, the required geometric inputs are fixed target rays, regular target representatives agreeing with those rays on a positive germ, pointwise compatible matrix rows including the source column, and a `FactorPath` for each row factor at that column. One realization of the rows supplies a base index. The source column belongs to that row at every sufficiently small positive parameter, so `columnIndex_bound` at the associated fixed endoscopic datum gives a uniform index bound. Combining this with the inverse estimates gives a `MatrixRay`. The existence of the rows and relative formulas remains a hypothesis.
