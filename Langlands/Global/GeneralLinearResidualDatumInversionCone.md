# The cone of a single Weyl term

`InInversionCone w x` requires $x_j\ge x_h$ for each pair $j<h$
with $w(h)<w(j)$. It contains the ordered chamber. For example, the
identity permutation imposes no inequalities. `RegularOnInversionCone w R`
requires analyticity of $R$ at every complex point whose real parts lie in
this cone. For each real $T$, it also requires a bound
$A(1+\|s\|)^N$ on the part with $|\Re s_i|\le T$ for every slot.
`AdmitsConeClearing w P f` asks for such an $R$ equal to $Pf$ whenever
all ordered real gaps exceed some common threshold.

This refines the clearing calculation of `GeneralLinearResidualDatumGapClearing`.
The factor indexed by $(j,h)$ needs only $\Re(s_j-s_h)\ge 0$. In the
bounded real slice the same difference has real part at most $2T$, and
$1+|\Im(s_j-s_h)|\le 2(1+\|s\|)$. Thus `HasPairClearing.cone` gives the
required analyticity and growth for each factor on the entire cone of
its permutation. The clearing is $s_j-s_h-1$ for equal labels and one
otherwise.

Taking products multiplies the constants and adds the degrees of the
bounds. For sums with a common clearing the constants add and the larger
degree suffices. In both cases one takes the larger agreement threshold.
The product over all inversions gives exactly the clearing polynomial
indexed by `dominantInversions L w`. Span induction in
`admitsConeClearing_of_mem_inversionProductSpan` gives this clearing for
any finite linear combination of the products with this permutation.
