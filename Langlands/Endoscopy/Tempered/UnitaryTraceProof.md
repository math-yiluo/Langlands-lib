# Triangular reduction for the quasi-split unitary group

`Langlands.Endoscopy.UnitaryRegular.unitaryTrace` proves
`Langlands.Endoscopy.UnitaryRegular.UnitaryTraceStatement`: over a field $F$
of characteristic zero, for a nonsquare unit $a$ and $E=F(\sqrt a)$, the
conjugation of $E/F$ is not the identity, and the half-trace form
$\beta(X,Y)=\tfrac12\operatorname{tr}_{E/F}\operatorname{tr}(XY)$ on the
unitary Lie algebra of the signed antidiagonal form satisfies
`TraceCartan.Realizes` for `CartanLines.unitary n a`. This is the unitary
calculation of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, pp. 190 and 192, for the model of Appendix A.3. There the torus
pairing is $\operatorname{tr}_{E/F}(X_1Y_1+\dots+X_rY_r)$ for $n=2r$, with the
additional term $\tfrac12\operatorname{tr}_{E/F}(X_{r+1}Y_{r+1})$ on the
trace-zero middle coordinate for $n=2r+1$.

## Conjugation, symmetry and nondegeneracy

Conjugation sends $\sqrt a$ to $-\sqrt a$; since $2\ne0$ it is not the
identity (`nontrivial`). Write $s_i=(-1)^i$ with indices starting at zero and
$i'=n-1-i$. Evaluating the Lie algebra equation at $(j,i')$ shows that $X$
lies in `lieSpace` exactly when
\[
  \overline{X_{ij}}+s_i s_j X_{j'i'}=0 \quad\text{for all } i,j
\]
(`mem`). The adjoint $A^*_{ij}=s_i s_j\overline{A_{j'i'}}$ (`adj`) satisfies
$(A^*)^*=A$ since $s_{i'}s_{j'}=s_i s_j$, so $A-A^*$ lies in the Lie algebra
for every matrix $A$ (`skew`). If $X_{ij}\ne 0$, take $A=X_{ij}^{-1}E_{ji}$.
The traces of $XA$ and $XA^*$ are $1$ and $-1$, the second by the entry
equation, so $\beta(X,A-A^*)=\tfrac12\operatorname{tr}_{E/F}(2)=2\ne0$. This
proves left nondegeneracy (`sep`); cyclicity of the matrix trace gives
symmetry.

## Triangular decomposition

Put $r=\lfloor n/2\rfloor$. The equivalence `place` enumerates the first $r$
rows, their reflections and, for odd $n$, the fixed middle row. The toral
diagonal (`diag`) has $x_i$ on the first rows, $-\bar x_i$ on the reflected
rows and $u\in E^0$ on the middle row. On the diagonal the entry equation reads
$\overline{X_{ii}}+X_{i'i'}=0$, and $\bar u+u=0$ is equivalent to
$\operatorname{tr}_{E/F}u=0$ (`star_zero`); hence these diagonals are exactly
the diagonals of the Lie algebra (`diag_lie`, `read_diag`). The reflection
$(i,j)\mapsto(j',i')$ preserves each strict triangle, so projecting onto
either one preserves the entry equation (`project`); let $U$ and $W$ be the
strictly upper and strictly lower parts (`strict`). The linear map adding a
toral diagonal and the two strict parts (`assemble`) is injective by disjoint
support and surjective by reading the diagonal and using the two projections;
`coords` is the resulting linear equivalence.

## The trace pairings

The trace of a product of a strictly upper triangular and an upper triangular
matrix vanishes term by term, as does its lower triangular counterpart
(`upper_pair`, `lower_pair`). For two toral diagonals `diag_trace` reindexes
the matrix trace by `place`. A pair of reflected rows contributes $x_iy_i$
and $\bar x_i\bar y_i$, which have the same trace by
`TraceCartan.trace_apply`, so the factor $\tfrac12$ cancels; it remains on the
single middle term in odd size. This is `TraceCartan.pairing a` with $r$
quadratic coordinates and $n\bmod 2$ middle coordinates, and
`TraceCartan.Realizes.blocks` yields the data
`CartanLines.unitary n a`.
