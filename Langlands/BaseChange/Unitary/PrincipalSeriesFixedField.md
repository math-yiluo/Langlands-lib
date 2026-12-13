# Integral parameters for the fixed quadratic subfield

For an unramified quadratic field with involution $c$, the residue field has
$q^2$ elements when the fixed field has residue cardinality $q$. A generator
of the upper multiplicative group has square outside the smaller residue
field, since $q^2-1>2(q-1)$. Choose an integral lift $x$. If $x$ and $c(x)$
had the same residue, the fixed integral element $xc(x)$ would reduce to
that square. Hence $\delta=x-c(x)$ is a skew unit and $t=x/\delta$ is
integral of trace one. This argument works in residue characteristic two.

The map $y\mapsto ty+c(ty)$ is a continuous additive retraction onto the fixed
field. Its restricted valuation agrees with the ambient normalized valuation.
`UnramifiedUnitaryDatum.fixedParameters` packages the parameters used by `PrincipalSeriesMiddleStep` and
`PrincipalSeriesOddMiddleStep` for the even and odd middle root groups.
