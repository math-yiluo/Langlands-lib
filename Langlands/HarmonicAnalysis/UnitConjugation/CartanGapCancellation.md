# Compact average cancellation across all noncentral Cartan cuts

Let \(F\) be a locally compact nontrivially normed field and \(A\) a finite-dimensional normed \(F\)-algebra with ultrametric distance, its module topology and its Borel \(\sigma\)-algebra. Fix a finite complete family of orthogonal idempotents \(p_i\) of \(A\), a compact set \(Y\) of parameters and a Schwartz–Bruhat test \(f\). `cartanGapCancellation` proves `CartanGapCancellationStatement`. There is an open neighborhood \(U\) of the identity in the unit group, and for every compact \(K\subseteq U\) a constant \(C\ge 1\), with the following property.

Let \(y\in Y\) be regular in \(A\) and commute with every \(p_i\). Assume the complete upper-fiber vanishing: for every noncentral idempotent \(e\) of \(A\) commuting with \(y\), every unit \(d\) and every additive Haar measure on the upper corner \(eA(1-e)\), the integral of \(f(d(1-z)y(1+z)d^{-1})\) over all \(z\) in the corner is zero. This hypothesis ranges over all such idempotents and not only over sums of subfamilies of the \(p_i\); the proof uses it at the subfamily sums. Let \(H\) be a compact subgroup of the unit group contained in \(K\), with a finite right-invariant measure, that contains every unit \(u\) with \(\lVert u-1\rVert\le r\) for some \(r>0\). Let \(\pi\) be a unit of \(F\) with \(\lVert\pi\rVert>1\), let \(n_i\) be integers and let \(a=\sum_i\pi^{n_i}p_i\) be the corresponding scalar unit. Let \(c\) be a unit and \(D\) a natural number with

\[
C\,\lVert\pi\rVert^{-D}\,\lVert c\rVert\,\lVert c^{-1}\rVert\le\lVert\eta(y)\rVert\,r .
\]

If the average over \(k\in H\) of \(f(c\,a\,k\,y\,k^{-1}a^{-1}c^{-1})\) is nonzero, then \(a\) equals a central unit times a scalar unit \(\sum_i\pi^{m_i}p_i\) with \(0\le m_i\le D\) times the number of idempotents.

For the proof, intersect the Gauss neighborhoods of the identity associated with all subfamily sums, and on a compact subset of that intersection choose one bound for Gauss cancellation over every cut. A cut is a sum \(e\) of a subfamily. If all exponents inside the cut exceed all exponents outside it by at least \(D\), then inverse conjugation by \(a\) on the upper corner \(eA(1-e)\) and forward conjugation by \(a\) on the lower corner \((1-e)Ae\) both have norm at most a fixed constant times \(\lVert\pi\rVert^{-D}\). For a noncentral cut with such a gap the Gauss estimate and the displayed inequality give zero compact average. Hence a nonzero average forces every cut with such a gap to be central, and `CartanExponentCutoff` then supplies the bounded exponents modulo the center.

This assembles the scalar-coordinate and cuspidal averaging steps of the truncation argument corresponding to Harish-Chandra, *Harmonic analysis on reductive \(p\)-adic groups*, Part VIII §8, Theorem 20 and Lemmas 53–57, printed pp. 117–125.
