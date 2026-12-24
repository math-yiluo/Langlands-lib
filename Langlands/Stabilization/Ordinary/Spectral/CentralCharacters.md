# Central character separation for local height coefficients

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3, pp. 56–57,
expands the character of a unitary representation on a local height
slice in the family $T(M_v,\zeta_v)$. In the unnumbered elliptic
expansion on p. 57 one may retain only the terms with unitary central
character. Here the translations can range over the full centre of
$M_v$, including elements outside the subgroup on which $\zeta_v$ is
prescribed.

For operators $\rho_z$ on a complex vector space $A$, `centralSpace`
consists of the linear forms $T$ with
$T\circ \rho_z=\omega(z)T$ for every $z$. This specifies the direction
of translation through its effect on the linear forms.
`span_inf_centralSpace` proves that the intersection of the span of a
family of simultaneous eigenforms with this space is spanned by the
members of the family in the space.

Choose finitely many generators for an expansion of $T$. If a
generator $U$ has character $\omega$, subtract its contribution and
apply induction to the remainder. If its character $\mu$ differs
from $\omega$, choose $z$ with $\mu(z)\ne\omega(z)$ and apply
$L(W)=W\circ\rho_z-\mu(z)W$. This kills $U$ and preserves the span
of the remaining generators. Since $L(T)=(\omega(z)-\mu(z))T$,
induction and division by the nonzero scalar give the claim.

`mem_mod_induced_of_central` applies this calculation on the compact
orbital quotient. It assumes a virtual character expansion with
central covariance and a split into elliptic terms and terms factoring
through constant terms. In the latter case the evaluations of the
constant term map must be among the specified induced distributions.
By `comp_mem_annihilator` these terms kill `inducedKernel`. For the
elliptic terms the hypothesis identifying those of unitary central
character as tempered applies with $\mu=\omega$. Thus $T$ belongs to
the sum of the tempered span and the annihilator of `inducedKernel`,
as required in `rapid_mod_induced` and `rapid_epsilonFibre`. The
calculation uses the expansion on compact classes before restricting
to height slices, so a central translation may change the height.
