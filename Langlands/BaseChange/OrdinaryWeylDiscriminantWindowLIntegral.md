# Nonnegative Weyl integration on a determinant window

`ordinaryWeylDiscriminantWindowLIntegral` proves
`OrdinaryWeylDiscriminantWindowLIntegralStatement`. Let \(G=\mathrm{GL}_n(F)\)
over a nonarchimedean local field \(F\), with Borel Haar measure \(\mu\).
Choose representatives \(T\) of the rational conjugacy classes of maximal
tori, with right-invariant Haar measures \(\mu_T\) on their rational points and
compatible measures \(\nu_T\) on the left quotients \(T(F)\backslash G\). For
a measurable \(f:G\to[0,\infty]\) and an integer \(c\), put
\(W_c=\{g:c\leq\operatorname{ord}_F(\det g)<c+n\}\). The formula is

\[
 \int_{W_c}|D(g)|^{-1/2} f(g)\,d\mu(g)
 =
 \sum_T\frac{1}{|W(T,F)|}
 \int_{T(F)_{\mathrm{reg}}\cap W_c}
   |D(t)|^{1/2}
   \left(\int_{T(F)\backslash G} f(x^{-1}tx)\,d\nu_T(x)\right)d\mu_T(t).
\]

All integrals and the sum have values in `ℝ≥0∞`. The inverse square root on
the left is formed in `ℝ` before applying `ENNReal.ofReal`, so it vanishes
at a zero discriminant. On the right the torus measure is pulled back to
the regular subtype and restricted to the indicated window.

The proof applies `ordinaryWeylMeasureDecomposition` with the local Haar
identities of `ordinaryWeylHaarLocalPushforwards`. Conullity of the regular
semisimple set gives the ambient measure itself. Integrating over the sum
of pushforwards brings the window indicator and inverse square root into
each product integral. Tonelli then places the orbital integral inside the
torus integral. The adjoint defect for a conjugate is linearly conjugate to
the original defect, so its characteristic polynomial, and hence its
discriminant coefficient, is invariant. The determinant order is also
invariant. This moves the window indicator to the torus variable and turns
the product of the positive Weyl density and its inverse square root into
the square root in the formula.

This is a measure-theoretic consequence of the ordinary Weyl formula in
Henniart and Lemaire, *Changement de base et induction automorphe pour
GLₙ en caractéristique non nulle*, Mém. SMF 124 (2011), II.2.10, formula (2),
printed p. 72. The square-root cancellation is the Weyl step in Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), Corollary 3 to Theorem 2, printed p. 106.
