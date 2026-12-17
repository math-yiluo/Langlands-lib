# The scalar exponential on the root field

In `Langlands.Endoscopy.Weighted`, `rootExpDisk p E` is the set
\(\{x : \|x\|^{p-1}<\|p\|\}\). For the estimates, \(E\) is a complete
ultrametric normed field of characteristic zero, \(p\) is prime and
\(\|p\|<1\). On a finite extension of \(\mathbf Q_p\) this condition on
\(x\) is \(v_{\mathbf Q_p}(x)>1/(p-1)\) for the valuation with
\(v_{\mathbf Q_p}(p)=1\).

`rootExpSlope x` is the sum of \(x^n/(n+1)!\), starting at \(n=0\).
It is defined by `tsum` on the whole field. The identities below concern
only the disk. In particular `rootExpSlope_mul` gives
\[
   \operatorname{rootExpSlope}(x)\, x = \exp(x)-1.
\]
`hasSum_root_exp` identifies the exponential with the convergent factorial
series. `norm_rootExpSlope_sub_one_lt` says that the slope belongs to
\(1+\mathfrak m_E\), including at zero. Consequently
`norm_exp_ratio_sub_one_lt` puts \((\exp(x)-1)/x\) in this group for
\(x\ne0\), so a character trivial on principal units takes the same
value at \(\exp(x)-1\) and at \(x\). `norm_exp_sub_one_eq` gives
\(\|\exp(x)-1\|=\|x\|\), also for \(x=0\).

The proof uses Bézout's identity and the ultrametric inequality to give norm
one to integers prime to \(p\). Put \(r=\|p\|^{1/(p-1)}\). Legendre's
bound \((p-1)v_p((n+1)!)\le n\) gives \(\|(n+1)!\|\ge r^n\).
The geometric majorant \((\|x\|/r)^n\) proves convergence and bounds every
term after the first strictly below one in norm. The open unit ball is
closed in the ultrametric topology, so it contains the sum of this tail.
Shifting the series gives the exponential identity. Adding one to the tail
then gives an element of norm one.

This derives the slope calculation from the scalar series and factorial
estimate at the start of Appendix B, p. 77 of Waldspurger,
*L'endoscopie tordue n'est pas si tordue, intégrales orbitales*
(`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`).
Application to a root differential requires its membership in the disk and
compatibility of the torus exponential with the character.
