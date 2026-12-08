# Covariance of the regularized simple numerator

Fix an adjacent reflection \(s=(i\,j)\), put \(a=z_i/z_j\), and
write \(M\) for the Haar mass of the integer ring. The regularized
numerator on a smooth principal-series vector is
\[
 Nf(g)=M(1-q^{-1}a)f(g)
       +(1-a)\int\bigl(f(\dot s^{-1}n_{ij}(t)g)
                  -f(g)\phi(\dot s^{-1}n_{ij}(t))\bigr)\,dt .
\]
The integrand in parentheses is compactly supported. On a root ball
\(\varpi^{-n}\mathcal O\) with \(n\ge 0\) containing that support,
the spherical truncation identity rewrites
\(Nf(g)\) as the truncated integral of \(f\), multiplied by \(1-a\),
plus \(M(1-q^{-1})a^{n+1}f(g)\).

For \(b\) in the upper Borel let \(\lambda=b_{jj}/b_{ii}\) and
\(e=\operatorname{ord}(\lambda)\). On sufficiently large balls the
affine change \(t\mapsto\lambda t+b_{ij}/b_{ii}\) replaces radius
index \(n\) by \(n-e\). Additive Haar scaling contributes \(q^e\).
The character of the upper triangular factor combines with that
Jacobian to give \(\chi_{z\circ s}(b)\). The same character enters
the tail because
\(\chi_z(b)=a^{-e}\chi_{z\circ s}(b)\).
The two truncated expressions therefore prove
\(Nf(bg)=\chi_{z\circ s}(b)Nf(g)\).

This construction realizes the Borel covariance needed for the
specialized simple intertwiner of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires, un lemme fondamental*,
V.4, specialization of the intertwining operators, printed
pp. 869–870.
