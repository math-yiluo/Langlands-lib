# Discriminant and phase in the twisted elliptic chart

In split isotropic coordinates, `skew` consists of the endomorphisms
\(X\) satisfying \(X_{ij}=-X_{j^*,i^*}\), where the star on indices exchanges
opposite axes. Its diagonal subspace `diagonal` is the toral Lie algebra.
For the twisted rotation \(A(a)\) of `EllipticDenominator`, `Stable` requires
that its adjoint action preserve both spaces. Write \(D(a)\) for the product
in that module. `RealEllipticDiscriminantStatement` asks for stability and
\[
 d_G(a)=\det(1-\operatorname{Ad}(A(a))\mid\mathfrak g/\mathfrak t)
       =D(a)D(a^{-1}).
\]
This is the factorization suggested by the two opposite triangular spaces.
Exchanging the axes of **all** pairs interchanges these spaces, inverts the
rotations and leaves the last exchange unchanged. The quotient in Lean is
by the entire diagonal subspace, including the distinguished coordinate.

The transfer factor calculation follows Kaletha–Mezo,
[§6.10, pp. 74–77, Lemma 6.10.2](https://arxiv.org/abs/2605.06922v1), for the
even orthogonal setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1](https://arxiv.org/abs/2410.13504v3). On the ordinary planes
\(i<j\) use \(a_j/a_i\) and \((a_i a_j)^{-1}\). The roots involving the last
plane are exchanged in pairs and give \(a_i^{-2}\). These are `orbitValue`.
Their index set has size \(m^2\) by mapping the first two families to the
strict triangles of an \(m\)-by-\(m\) square and the third to the diagonal.
`denominator_orbitValue` identifies their product of differences with \(D(a)\).

For a finite family \(z\), let \(D_z=\prod_j(1-z_j)\). With the positive-root
\(a\)-data equal to \(i\) and negative-root \(\chi\)-data given by the complex
sign, the module uses
\[
 \Delta_{II}(z)=\prod_j \operatorname{sgn}_{\mathbb C}((z_j-1)/i)^{-1},
 \qquad \Delta_{IV}(d)=\sqrt{|d|}.
\]
`phase` extends \(w/|w|\) by zero. Since \((z_j-1)/i=i(1-z_j)\), multiplying
phases gives \(\Delta_{II}(z)=(i^{\#z}D_z/|D_z|)^{-1}\). For \(D_z\ne0\),
`ratio` proves \(\Delta_{IV}(D_z\overline{D_z})/\Delta_{II}(z)=i^{\#z}D_z\).
If ordinary coordinates are unitary, the product at \(a^{-1}\) is conjugate
to the product at \(a\), with no restriction on the last coordinate. Under
the discriminant statement and simple spectrum, `factor` thus gives
\(\Delta^G_{IV}=|D(a)|\) and \(\Delta^G_{IV}/\Delta^G_{II}=i^{m^2}D(a)\).

For a connected side supplied by a family \(z\) with \(D_z\ne0\), use
\(d_H^{\rm disc}=D_z\overline{D_z}\) as discriminant input. Let \(d_H\)
denote its split rank. Under the numerical hypotheses
\(2q_G=m+m^2\) and \(2q_H=d_H+\#z\), `comparison` deduces
\[
 \frac{i^{d_H}}{i^m}\,
 \frac{\Delta^G_{II}/\Delta^H_{II}}{\Delta^G_{IV}/\Delta^H_{IV}}
 =\frac{(-1)^{q_G}}{(-1)^{q_H}}\frac{D_z}{D(a)}.
\]
Here \(q_G\) corresponds to the fixed group. The proof collects the powers
of \(i\) and uses that each sign is self-inverse. The epsilon phase is the
explicit scalar shown, in the convention where the sign character contributes
\(i\). Its identification with the local constant, the connected root data,
the dimension hypotheses and the general transfer factor normalization still
require separate comparisons.
