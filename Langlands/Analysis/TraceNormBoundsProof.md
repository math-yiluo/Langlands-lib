# Diagonal, ideal and series estimates for the trace norm

`Langlands.Analysis.OperatorIdeals.traceNormBounds` proves
`TraceNormBoundsStatement` for complete complex inner product spaces. Write
$L_A=\sqrt{AA^*}$ for the positive left modulus and $N_b(A)$ for
`traceNormIn b A`, the sum of its real diagonal in the Hilbert basis $b$.
The argument derives the inequalities from Hilbert space identities and
`leftModulusFactorization`, `traceNormBasisIndependence` and `operatorTraceBasis`.
The basis and series indices can be arbitrary sets.

## A finite diagonal estimate

Let $X:E\to F$ and $Y:F\to E$ be bounded linear maps. Suppose a real family
$f_j$ has sum $M$ and $\|Xb_j\|\,\|Y^*b_j\|\le f_j$ for every $j$.
For a Hilbert basis $c$ of $F$ and a finite set $s$ of its indices,
`sum_abs_diagonal_comp_le` gives
$$
  \sum_{i\in s}|\langle c_i,XYc_i\rangle|\le M.
$$
Indeed, expanding $\langle X^*c_i,Yc_i\rangle$ in $b$ gives terms
$\langle c_i,Xb_j\rangle\langle Y^*b_j,c_i\rangle$. For each fixed $j$,
Cauchy–Schwarz in $i$ and Bessel's inequality bound the sum of their absolute
values over $s$ by $\|Xb_j\|\,\|Y^*b_j\|$. The lemma `sum_norm_le_of_hasSum`
applies the triangle inequality to each finite partial sum in $j$, interchanges
the two finite sums and takes the limit. Continuity of the norm and finiteness
of $s$ suffice to pass to this limit.

## Testing against contractions

For any bounded endomorphism $D$, `leftModulusFactorization` gives
$D=L_D W$ with $\|W\|\le 1$. Since $L_D$ is self-adjoint and $L_D^2=DD^*$,
we have $\|D^*x\|=\|L_Dx\|$. Hence $\|WD^*x\|\le\|L_Dx\|$ and
$$
  \operatorname{Re}\langle WD^*x,L_Dx\rangle
  =\operatorname{Re}\langle D^*x,D^*x\rangle=\|L_Dx\|^2.
$$
These force $WD^*x=L_Dx$ by `eq_of_norm_le_re_inner_eq_norm_sq`. Taking adjoints
gives $L_D=DU$ for the contraction $U=W^*$.

Thus a uniform upper bound on all finite absolute diagonal sums of $DU$ for
contractions $U$ bounds all finite sums of the nonnegative real diagonal of
$L_D$. This proves its summability and bounds its sum. The basis characterization
in `traceNormBasisIndependence` then gives `IsTraceClass D`. This is the argument
of `traceNorm_of_diagonal_bound`.

## Trace and bounded composition

For trace-class $A$ put $S=\sqrt{L_A}$, so $S^*=S$ and
$\|S b_j\|^2=\operatorname{Re}\langle b_j,L_A b_j\rangle$. This family has sum
$N_b(A)$ by `traceNormBasisIndependence`. Write $A=S^2 W$ with $W$ contractive.
For $B:E\to F$ and $C:F\to E$ of norms at most $p$ and $q$, take
$X=BS$ and $Y=SWC$ in the finite diagonal estimate. Then $XY=BAC$ and
$$
  \|X b_j\|\,\|Y^*b_j\|\le p\,\|S b_j\|^2 q.
$$
This bounds every finite absolute diagonal sum by $pN_b(A)q$.

Taking both maps to be the identity, of norm at most one, gives the second
inequality in
$$
  |\operatorname{tr} A|\le\sum_i |\langle b_i,A b_i\rangle|\le N_b(A).
$$
Here `operatorTraceBasis` supplies absolute summability and the trace formula,
so the first inequality is the triangle inequality. For the ideal bound,
replace $C$ by $CU$ for each contraction $U$ on $F$. Since $\|CU\|\le\|C\|$,
the contraction test proves that $BAC$ is trace class on $F$ and
$N_c(BAC)\le\|B\|N_b(A)\|C\|$.

## Finite-rank series

For finite-rank $T$ and a contraction $U$ on $E$, factor $TU$ through
$R=\operatorname{range} T$. Take $X$ to be the inclusion of $R$ in $E$ and
$Y$ to be $TU$ with codomain restricted to $R$. In an orthonormal basis of
$R$ each product of norms in the finite diagonal estimate is at most $\|T\|$,
since the inclusion preserves norms and $\|Y^*\|=\|Y\|\le\|T\|$. The resulting
bound is $\dim_{\mathbb C}(R)\|T\|$.

Given `HasSum T A` in operator norm, applying the continuous linear functional
$D\mapsto\langle b_i,D U b_i\rangle$ gives the corresponding scalar sum for
each $i$. Applying `sum_norm_le_of_hasSum` again, now with the summable weights
$\operatorname{rank}(T_j)\|T_j\|$, bounds every finite absolute diagonal sum
of $AU$ by the sum of these weights. The contraction test gives both trace-class
membership of $A$ and the same upper bound for $N_b(A)$.
