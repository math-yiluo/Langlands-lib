# The trace-dual shift in even orthogonal type

This calculation connects the rational model in AGIKMS, Appendix A.3
with the normalization in Appendix D.5 for the Whittaker test of
Appendix D.3. Work over a field \(F\) of characteristic zero. Write
\(e_i,f_i\) for the paired hyperbolic axes, numbered from zero, and
\(p,q\) for the binary plane with Gram matrix
\(\operatorname{diag}(2,-2d)\).

`EvenShift.level` assigns \(i\) to \(e_i\), \(2m-i\) to \(f_i\) and
\(m\) to both \(p\) and \(q\). `mirror` interchanges the two axes of
each hyperbolic pair and fixes the binary plane axes. `next` denotes
the next left axis after \(e_i\), using \(p\) after the last one.

`EvenShift.shift` is the matrix \(S\) sending \(e_i\) to its successor
and \(f_{i+1}\) to \(-f_i\). For \(m>0\) it sends \(p\) to
\(-2f_{m-1}\) and kills \(q\) and \(f_0\). For \(m=0\) it is zero.

`EvenShiftStatement` asserts that \(x=S/2\) lies in the rational Lie
algebra, is nilpotent with \(x^{2m}\ne 0\), and has negative simple
form after passing to split coordinates. Its entries raise the level
by one and for each Lie algebra element \(z\),
\[
  \operatorname{tr}(xz)=\sum_{i=0}^{m-1} z_{e_i,\operatorname{next}(i)} .
\]
These are exactly the adjacent coordinates through the first middle
axis. The Lie centralizer of \(x\) has dimension \(m+1\) and vanishes
in every strictly upper block for the indicated levels.
