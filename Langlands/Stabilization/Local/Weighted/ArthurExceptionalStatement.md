# The three exceptional residue characteristics

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5(1)–(2), pp. 194–196, compare the modified sum with
the sum of II.1.2(2), p. 186. `ArthurExceptionalLaws` evaluates
the residual logarithmic vector in that comparison using the bound
of II.1.9(7), pp. 212–213. The following explicit small-prime formula
is a consequence of the comparison.

Write \(p\) for the residue characteristic, \(U\) for the nonzero
ambient restricted roots and \(I\) for their indivisible generators.
For \(\alpha\in I\), let \(d_n\) be the projected modified exponent
minus the projected Arthur exponent at \(n\alpha\). The projection
formula gives zero at absent multiples. Then
\[
 \sum_{n\ge1,\ n\alpha\in U}\log|n|_F\,d_n
 =\log|p|_F\,v_p(\alpha),\qquad
 v_p(\alpha)=
 \begin{cases}
 d_2+2d_4+d_6 & p=2,\\
 d_3+d_6 & p=3,\\
 d_5 & p=5,\\
 0 & p>5 .
 \end{cases}
\]
Here `exceptionalVector` is \(v_p\). The absolute value satisfies
\(|\varpi|_F=q^{-1}\). Keeping \(\log|p|_F\) retains the ramification
factor. These are the vectors before applying the imaginary spectral
parameter divided by two.

Under the partition of the centralizer roots by positive strings,
`ArthurBalance` is equivalent to \(v_p(\alpha)=0\) on all the rays.
This gives a sufficient condition for agreement of the perturbation
sums near one off the walls, agreement of their limit values, and
transfer of convergence from the modified sum. Both use the same
discriminant square root, twisting character and orbit quotient
measure. The equivalence concerns balance on each ray. Equality
after summation and passage to distributions may also involve
cancellation between terms.
