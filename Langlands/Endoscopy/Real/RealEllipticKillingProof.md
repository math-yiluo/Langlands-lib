# The adjoint trace on paired orthogonal axes

`Langlands.Endoscopy.Real.realEllipticKilling` proves
[`RealEllipticKillingStatement`](RealEllipticKillingStatement.md) by a matrix
calculation. Put $N=2(m+1)$ and write $X,Y$ also for the matrices of elements of
$\mathfrak g=\texttt{EllipticKilling.algebra}\ m$. Write $i^*$ for the axis
paired with $i$. The transpose relative to the pairing is
$R(A)_{ij}=A_{j^*i^*}$. It preserves trace by reindexing the diagonal. Since
$R(X)=-X$ by `skew_entry`, every element of $\mathfrak g$ has trace zero.

## Passing to all matrices

Let $I$ be the inclusion in the matrix space and let $P$ take a matrix to
its skew part, so $IP(A)=(A-R(A))/2$. The involution on the axes ensures that
this matrix is skew. The lemma `project_matrix` gives $PI=1$ on $\mathfrak g$.
For any endomorphism $T$ of $\mathfrak g$, `trace_via_projection` uses
`LinearMap.trace_comp_comm'` and the matrix-unit basis to obtain

$$
\operatorname{Tr}_{\mathfrak g}(T)
=\operatorname{Tr}_{\mathfrak g}(TPI)
=\operatorname{Tr}_{M_N}(ITP)
=\sum_{i,j}(ITP(E_{ij}))_{ij}.
$$

For arbitrary matrices $U,V$, `trace_project_mul` computes the sum for a
two-sided product. Indeed, $(UE_{rs}V)_{ij}=U_{ir}V_{sj}$ and
$R(E_{ij})=E_{j^*i^*}$, so

$$
\begin{aligned}
\sum_{i,j}(U\,IP(E_{ij})\,V)_{ij}
&=\tfrac12\sum_{i,j}(U_{ii}V_{jj}-U_{i j^*}V_{i^* j})\\
&=\tfrac12\bigl(\operatorname{tr}(U)\operatorname{tr}(V)
              -\operatorname{tr}(U R(V))\bigr).
\end{aligned}
$$

The second equality replaces $j$ by $j^*$ in the second sum.

## The four commutator terms

`killingForm_apply_apply` takes $T=\operatorname{ad}X\circ\operatorname{ad}Y$.
In matrices this sends $Z$ to $XYZ-XZY-YZX+ZYX$. Set
$t=\operatorname{tr}(XY)=\operatorname{tr}(YX)$. For the first and last
terms, the pairs $(U,V)$ are $(XY,1)$ and $(1,YX)$. Each contributes
$(Nt-t)/2$ since $R(1)=1$ and $R$ preserves trace. For $(X,Y)$ and $(Y,X)$,
tracelessness kills the product of traces and skewness makes
$\operatorname{tr}(U R(V))=-t$. Each middle term thus contributes $-t/2$
after its commutator sign. The total is $(N-2)t=2mt$. This also gives zero
for a single pair of axes, when $m=0$.
