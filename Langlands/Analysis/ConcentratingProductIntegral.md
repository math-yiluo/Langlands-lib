# Integrals against concentrating finite product measures

`ConcentratingProductIntegralStatement` concerns a finite family of spaces
\(X_i\) and a family of finite measures \(\mu_{b,i}\) on each space. Along a
filter in \(b\), the total mass and the mass on every open neighborhood of
\(p_i\) tend to the same number \(m_i\). If a complex integrand \(f_b(x)\)
is eventually measurable in the almost-everywhere strong sense and bounded
uniformly, and tends to \(z\) jointly as \(b\) follows the filter and \(x\)
approaches \(p\), then
\[
\int f_b(x)\,d\!\left(\textstyle\prod_i\mu_{b,i}\right)(x)
  \longrightarrow \left(\textstyle\prod_i m_i\right)z.
\]
The bound in the statement is on \(\lvert f_b(x)-z\rvert\).

`concentratingProductIntegral` takes a rectangle of open neighborhoods of
\(p_i\) on which \(f_b-z\) is uniformly small for \(b\) sufficiently far along
the filter. By the product formula for the measure of a rectangle, the mass
of its complement tends to zero. The proof splits the integral of \(f_b-z\)
over the rectangle and its complement. The first term is bounded by the
smallness parameter times a uniform bound on the total mass. The second is
bounded by the uniform bound on the integrand times the complementary mass.
The constant contribution integrates to \(z\) times the total mass.

This estimate applies to a joint integrand in finitely many local
coordinates in a residue computation. The product structure enters through
the measures and the neighborhood rectangles.
