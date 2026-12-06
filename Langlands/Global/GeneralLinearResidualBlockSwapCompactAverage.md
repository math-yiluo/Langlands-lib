# Compact Levi averaging for the local block-swap integral

The compact target Levi acts on the local rectangular matrix coordinates
by \(X\mapsto aXb^{-1}\), with \(a\in\mathrm{GL}_{t+1}(\mathcal O_v)\) and
\(b\in\mathrm{GL}_{r+1}(\mathcal O_v)\).
`measurePreserving_localBlockSwap_mul` uses the rectangular Haar change
of variables and the fact that the determinants of integral general linear
matrices have norm one.

`localBlockSwapCompactAverage` integrates these translates of a kernel
against the product of the two compact probability Haar measures. For a
continuous integrable kernel, `integral_localBlockSwapCompactAverage`
shows that the average is integrable and has the same integral as the
kernel. The integral of the absolute value of every translate agrees with
that of the kernel, which supplies the product-integrability hypothesis
for Fubini.

This is the change of variables along the compact Levi for the finite-place
block-swap integral used in the unramified normalization in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, pp. 606–607.
