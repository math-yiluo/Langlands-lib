# Compact ordinary tests with prescribed central average

For a group with integer degree $o$ and Haar measure $m$ on the centre,
`kpCentralWindowScale` is the reciprocal of the central mass of the window
$0\le o<k$, using the real value of the measure. Suppose $k>0$, the degree
is continuous and some central element has degree $k$. For a function $f$
transforming by the inverse of a central character $\chi$, nonzero at $1$,
with compactly supported window restriction, the central mass is positive
and finite in a Hausdorff topological group. Indeed the window is open and
the central part lies in the preimage of the compact support under the closed
embedding of the centre. By `measure_mul_mem_degreeWindow`, every translate
has the same central mass. Multiplying the window restriction by
`kpCentralWindowScale` and a scalar $a$ therefore gives central average
$af$ against $\chi$.

`exists_kpOrdinaryWindow` specializes this to the determinant order for
$\mathrm{GL}_r$ over a nonarchimedean local field, $r>0$. Assume an
irreducible supercuspidal square-integrable representation with prescribed
central character. Given Haar measures on the group, centre and central
quotient, the result supplies a Schwartz–Bruhat function with nonzero trace
on the representation, vanishing two-sided constant terms and central
average equal to a normalized coefficient for the chosen quotient measure.

The proof uses `BaseChange.SupercuspidalCutoff`. Choose a smooth dual pair
$(s,L)$ with $L(s)=1$. For the form built from $L$ take the functional
$\ell(x)=B(x,s)$. Positivity gives $\ell(s)\ne0$. The cut-off inverse
coefficient has a rank-at-most-one integrated action by Schur's lemma.
The nonzero pairing `integral_cutoff_formDual_ne_zero` shows that its trace
is nonzero. Square-integrability makes the central character unitary, so
the weight in `form_rho_inv_self` is one. The inverse coefficient is thus
the conjugate of the forward coefficient. Multiply the cut-off function by
the central window scale and by $d\,\overline{\ell(s)^{-1}}$, where $d$
is the formal degree. The resulting central average has normalized pair
$(\ell(s)^{-1}s,\ell)$, and the nonzero rescaling preserves the trace
nonvanishing and the constant-term conditions.
