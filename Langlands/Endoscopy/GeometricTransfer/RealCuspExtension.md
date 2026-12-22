# Local extension of the real inverse transfer sum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.13, pp. 101–105, reduce regularity of the inverse on elliptic cuspidal families to a finite sum near each semisimple base point. `smooth_inverseSum` implements the smoothness argument on pp. 103–105 from the local diagram and the smooth stable germs.

`SmoothAlong R f` means that one function smooth on a neighbourhood of zero agrees with $f$ on the regular points $R$ near zero. The lemmas `neighbourhood` and `of_neighbourhood` pass between the filter formulation and a single open set with a $C^\infty$ representative. No continuity at singular points is required of the original function.

A `Branch` contains the target real tangent space, the continuous linear lift $X\mapsto Y_k$, the target regular locus and sign, the local transfer factor, the remaining part of its inverse and the finite family of restricted roots evaluated by real linear coordinates. Write $D_k$ for the transfer factor. `Branch.Chart` records the geometric identifications used in the proof. On sufficiently small regular points the lift is regular, each source centralizer root coordinate is nonzero, and the products of the root contributions equal the source sign, the inverse target sign and the inverse root factor, respectively. The last product times `imp` gives $D_k^{-1}$. Smooth extendibility of `imp` is an input. The chart allows a fixed nonzero normalization to be absorbed in this term.

By `RealRoot.Root.extension`, the combined contribution of a root extends smoothly on its line and agrees at all required coordinates. `Chart.signed` pulls these extensions back and multiplies them. `Chart.summand` multiplies this product by `imp` and the pullback of a smooth representative of the signed stable family. The two target signs cancel on the regular set. Finally, for

$$\varphi(X)=c\sum_k D_k(X)^{-1}\varphi_k(Y_k(X)),$$

`smooth_inverseSum` gives a smooth extension of $\Delta_\eta(X)\varphi(X)$. The constant $c$ can include the twist determinant, the component index and the reciprocal orbit count. Distinct summands can have the same endoscopic datum and the same limiting semisimple point. Construction of the charts and the inverse formula, and realization of signed smooth families by test functions, are additional inputs in applying this calculation to real groups.
