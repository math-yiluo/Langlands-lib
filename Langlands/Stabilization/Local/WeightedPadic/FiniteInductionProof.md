# Finite-length traces under normalized constant terms

`TraceImage.Separation.finiteInduction` proves `FiniteInduction`. The proof
extends the kernel and trace calculations in `InductionKernelProof` and
`InductionTraceProof` to the zero-parameter section model of
`FiniteInductionModelProof`. No inverse for the twisting operator is needed.

Let $\pi$ be the finite-length inducing representation, $A$ its twisting
operator and $(\tau,B)$ the corresponding induced data. For a test $f$ on the
ambient group, `InductionEntries.inductionEntries` gives Levi tests $b(x,k)$
indexed by an ambient point $x$ and compact point $k$. The column at $k$ sends
$v$ to the section with value $\pi(b(x,k))Av$ at $x$, where the action of a
test denotes integration. This is a section by the covariance and common
right level of the entries, using the translation law for integrated action.
The model realizes these sections and evaluation shows that each column is
linear.

Apply an arbitrary algebraic functional to the evaluation of $\tau(f)Bw$.
The resulting scalar matrix coefficient multiplied by $f$ is continuous with
compact support. The twisted Iwasawa formula and the integral rearrangement
from `InductionKernelProof` apply. The origin law evaluates the integrand,
and the radical acts trivially on the left of a section and lies in the
kernel of the twisting character. This gives the integral over $k$ of the
column at $k$ applied to $w(k)$, with weight $\omega(k)$, tested at the same
point and functional.

Both the columns and the range of $\tau(f)B$ lie in the finite-dimensional
space $W$ fixed by the common level $J$. On $W$ the integrand apart from the
character factors through the finite set of compact cosets modulo $K\cap J$.
The weights from `InductionTraceProof` therefore express the operator on $W$
as a finite sum of column-after-evaluation maps. The same weights express the
normalized constant term of $f$ as the sum of the diagonal entries. Reversing
each factorization under the trace gives precisely the Levi twisted trace of
that diagonal entry. Linearity then yields the distribution identity and
span induction gives the asserted inclusion.
