# Changing the character basis in trace expansions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.5, printed pp. 1125–1127, pass from (3) to (4) by change of basis and obtain (5) by transfer. `TraceMatrixStatement` treats the common operation on the spectral integral. The basis or transfer coefficients and the character identities are inputs.

`TraceSpaces` indexes characters $\chi_i(f,x)$ on measured real normed spaces $X_i$. The intended indices include the affine subspace and can include a finite outer index for an ordinary or transferred term. For two such systems on the same tests $f$, a `Matrix` has edges $e$ from rows $i$ to columns $j$, written $s(e)=i$ and $t(e)=j$. Each row and column has finitely many edges, with no requirement that the matrix be square or invertible. With compatible fixed measures, the coordinate identification $m_e:X_i\to Y_j$ preserves measure and its inverse is an affine isometry. The input and output formulas are
\[
 \chi_i(f,x)=\sum_{s(e)=i} c_e\psi_{t(e)}(f,m_e x),\qquad
 v_j(a,y)=\sum_{t(e)=j}c_e\,u_{s(e)}(a,m_e^{-1}y).
\]
`push` gives $v$. In the transfer application the row identity incorporates transfer of the constant term and expansion in the chosen basis. The coefficient is the same in both sums because the spectral integral is bilinear. A column with no edges gives the zero function, as in the enlargement of the families before (6).

Assume that for each $f$ only finitely many target characters are nonzero as functions, a support condition for the $K$-finite application. Also assume integrability of every individual transferred product (`Products`). If the source families satisfy `TraceControl.Rapid` and represent $J(a,f)$, then so do the output families with the same test control. Here representation means integrability of each product and unconditional convergence of the sum of integrals to $J(a,f)$. The estimate uses `TraceEstimatesStatement`. The statement does not construct the endoscopic transfer matrix or derive the support condition.
