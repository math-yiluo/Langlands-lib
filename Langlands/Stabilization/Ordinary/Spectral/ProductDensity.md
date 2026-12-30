# Ordinary level trace on product fibres

The comparison of level characters in Arthur, *A stable trace formula I*,
§3, pp. 38–39 and §6, pp. 88–89, (6.6), motivates the following auxiliary
integration formula.

`ProductFibres` specifies closed local subgroups \(H_v\) whose product lies
in the level domain, Haar measures \(dy_v\), and points \(s(x)\) in that
domain. The parameterization is \(p(x,y)=s(x)y\). Assume it takes
\(d\nu(x)\prod_v dy_v\) to the stipulated level measure, with \(\nu\)
s-finite. For a realized family of kernels, an outer index \(i\) and a
traceable unitary class, assume a finite expansion of the density from
`LevelDensity` for almost every \(x\) and then almost every \(y\),
\[
 d_i(p(x,y))=\sum_t w_t(x)\prod_v c_{x,t,v}(y_v).
\]
Each \(c_{x,t,v}\) is continuous on \(H_v\). For every middle index \(k\),
`trace_product` computes the ordinary trace of the associated projected
test as
\[
 \int \sum_t w_t(x)\prod_v
 \left(\int_{H_v} k_v(s(x)_v y_v)c_{x,t,v}(y_v)\,dy_v\right)d\nu(x).
\]
Here \(k_v\) denotes the local kernel at the component of \(k\).

`localPoint_closed` proves that translation of each subgroup is a closed
embedding. Thus compact support of \(k_v\) gives integrability of each
local integrand. `integrate_product` uses `Realization.middle_apply`,
distributes the finite sum and applies the finite product integral formula
to each summand. `trace_fibres` and almost everywhere equality give the
outer integral. This proof requires the displayed expansion and the
measure identity. It does not presume that integrating each summand
separately in the outer parameter is justified.
