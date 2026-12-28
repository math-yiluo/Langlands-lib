# The section kernel of twisted induction

Fix a nonarchimedean source Levi chart \(L\) in characteristic zero, a
tempered twisted representation \((\pi,A)\) of the Levi and height
coordinates \(e\). For an imaginary parameter \(\nu\) and a Levi test
\(b\), `InductionKernel.entry` is
\[
 E_\nu(b)v=\int_M b(m)\,\mathrm{phase}(e(H_M(m)),\nu)\,
                      \pi(m)Av\,dm .
\]
This uses the integrated action on the height multiple of \(b\), with
the Levi Haar measure and the zero origin of `twistedHeight`.

`InductionKernel.Statement` assumes `InductionEntries.Statement` and
`TwistedIwasawa.Statement`. Let \(R_\nu\) transport the section space at
zero to the one at \(\nu\), and suppose the representation and twist
operators satisfy `WeightedPadic.Induces`. Write \(T_\nu(f)\) for their
integrated twisted action and \(B(x,k)\) for the Levi tests specified
by `InductionEntries.Values` for the ambient test \(f\).

There are linear maps \(C_k\) from the space of \(\pi\) into the section
space at zero satisfying
\[
 (R_\nu C_k v)(x)=E_\nu(B(x,k))v.
\]
For every section \(w\) at zero, every group point \(x\), and every
algebraic linear functional \(\ell\) on the space of \(\pi\),
\[
 \ell((R_\nu T_\nu(f)w)(x))=
 \int_K \omega(k)\,\ell\big((R_\nu C_k((R_\nu w)(k)))(x)\big)\,dk .
\]
The measure here is the compact factor of the chart. Evaluation occurs
after transport by \(R_\nu\) on both sides.

The kernel identity is derived from Waldspurger, *La formule des traces
locale tordue*, arXiv 1205.1100v2, §2.5 (3), p. 37, by integrating
the section action. The radical acts trivially on the character and
on the left of sections, so its integral enters \(B\). The compact
character remains outside the entry.
