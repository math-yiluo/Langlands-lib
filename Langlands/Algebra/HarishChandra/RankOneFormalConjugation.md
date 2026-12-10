# Formal conjugation in rank one

The polynomial \(x\mapsto(a+x)^2\) has linear coefficient \(2a\).
`exists_squareRoot_arc` applies formal inversion to this polynomial and
adds \(a\) to the resulting arc.

For a normalized \(\mathfrak{sl}_2\)-triple \(e,f,h\), let
\(r^2=s^2+bc\) with \(r\) having the same constant coefficient as \(s\).
If this coefficient is a unit and \(b,c\) have zero constant coefficient,
then both \(2r\) and \(s+r\) are units. In `exists_rankOne_arcs` the
parameters \(v=c/(2r)\) and \(u=-b/(s+r)\) give the coordinates of the arc
obtained by applying \(\exp(v\,\operatorname{ad} f)\) and then
\(\exp(u\,\operatorname{ad} e)\) to \(rh\). The formula preserves
\(s^2+bc\), the variable that occurs in the restriction of an even
polynomial.
