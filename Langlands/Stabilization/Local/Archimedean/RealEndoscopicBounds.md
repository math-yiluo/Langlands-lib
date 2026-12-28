# Uniform bounds after endoscopic transfer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.6.6, pp. 1094–1096, defines first maps for each elliptic relevant datum and gives the chamber identity (1) on p. 1095. The stable chamber identity is IX.6.2. The proper Levi case is intended for cancellation.

`RealFirst` uses one endoscopic family and stable subtraction system per datum $e$. With the stable rows already descending, its `first` map is the sum
\[
 \sum_s i_{\tilde M'}(\tilde G,\tilde G'(s))\, S\theta^{G'(s)}_{M'}(f^{G'(s)}).
\]
The coefficients, transfers and stable rows are those in `EndoscopicFamily.theta` with `base` obtained by projecting the given ordinary row. This uses stable lifts for every term. Where there is an identity parameter its transfer is intended to be stable projection, with coefficient one. Descent then gives the same value as the ordinary-input convention in IX.6.6. `BoundedTransfer` assumes descent and existence of ordinary representatives of the transferred classes with uniformly bounded types on each input type bound.

`RealEndoscopicBoundsStatement` assumes the finite sum formula on representatives (`EndoscopicFamily.FamilyStatement`) and the assembly identity $\operatorname{tr}_e(\Theta f)=\mathrm{first}_e(f)$ at each datum. It has two conclusions.

* For any increasing family of target submodules indexed by a nonempty join semilattice, bounds of the stable summands in these submodules give bounds on all $\operatorname{tr}_e(\Theta f)$ with a common index at fixed input types. This works in particular with submodules indexed by finite sets of compact types. It concerns the transfers themselves. Recovering type bounds in the source Levi space also uses a uniform compact inverse estimate.
* Assume the shifted height evaluations $Y$ on the assembled target are sums of evaluations $Y'_e$ on its transfers, with spectral transfer coefficients incorporated in $Y'_e$. If the stable summands satisfy the uniform chamber identity for these evaluations, then for each input type bound there is a common depth such that
\[
 \sum_P \omega_P(X) Y(\pi,\nu_P,X)(\Theta f)=0
\]
for all tests within that bound, all indexed elliptic inputs, all contours deeper than the threshold and all heights. This deduction uses no separate assertion about continuation of the spectra.
