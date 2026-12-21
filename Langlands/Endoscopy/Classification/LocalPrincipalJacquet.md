# Jacquet comparison by central translation

`GLComparison.JacquetStatement` gives a conditional route to the
[principal Jacquet comparison](LocalPrincipalData.md) of Xu, *On Mœglin's
parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*,
Appendix A, (A.2), pp. 946–947. The central translation argument comes
from Xu, *On the cuspidal support of discrete series for p-adic quasisplit
Sp(N) and SO(N)*, arXiv:1504.08364, “Casselman's formula and Application”,
source `1504.08364.tex`, lines 2711–2769. There the identities for
characters in a contracting region and the discriminant ratios yield an
identity with the normalization of Jacquet modules. A central character
argument recovers its value at the identity.

Here the additional hypothesis `PrincipalData.DeepLifts` formulates a
test-function version of the input to that last argument. Given matching
Levi tests $(\phi,(\psi_b)_b)$ at a stable cut $s$, it asks for central
elements $a,a'_b$, nonzero scalars $\chi_b$ and ambient test pairs
$(f_n,t_n)$ indexed by natural numbers. The pairs match for all sufficiently
large $n$. With $L_z f(y)=f(z^{-1}y)$, the following equalities must hold
eventually for the GL input and for each ordinary irreducible $\pi$,
respectively,

$$
 \Theta(f_n)=J_s(L_{a^n}\phi), \qquad
 \Theta_\pi(t_n)=\sum_{b\in\operatorname{weyl}(s)}
 \chi_b^n J_{q_b}(\pi)(L_{(a'_b)^n}\psi_b).
$$

The ordinary threshold may depend on $\pi$. The tests themselves must be
common to all $\pi$. The character multipliers allow a central factor for
each embedding. All traces use the normalized modules and the measures
fixed in the charts. The condition specifies the eventual identities
without imposing a particular choice of cocharacter or construction of
the tests.

The conclusion gives the required sum on the original Levi tests for
every virtual character that transfers to $\Theta$. Finite support permits
a common threshold for its terms. The passage from pointwise character
formulas to the simultaneous test lifts is a separate geometric and
analytic hypothesis here. No such construction is asserted in this
statement.
