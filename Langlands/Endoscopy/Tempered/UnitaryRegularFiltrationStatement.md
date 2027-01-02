# Whittaker filtrations at regular unitary nilpotents

`Langlands.Endoscopy.Tempered.UnitaryRegularFiltrationStatement` is an
internal result for the comparison of regular nilpotent coefficients in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, Appendix D.4, p. 189.
It extends the filtration at the opposite shift by changing the cyclic
basis of the defining representation.

Let $F$ be a nonarchimedean local field of characteristic zero, let
$E=F(\sqrt a)$ for a nonsquare $a$, and take the quasi-split unitary
group in $n+1$ variables with signed antidiagonal matrix $J$. Fix the
additive character $\psi$ and the scale $c\in F^\times$. Use the stated
module topology, local compactness, total disconnectedness and Borel
structures. Assume a chart at zero given by the matrix exponential, with
value one at zero, and linear maps $d(z)$ given by $[z,-]$.

For every nilpotent Lie element $y$ with $y^n\ne0$, there is an invertible
matrix $Q$ over $E$ with $Q^*JQ=rJ$ for some nonzero $r\in E$ and
$Q^{-1}yQ$ equal to the opposite shift. Conjugation $g\mapsto Q^{-1}gQ$
induces a continuous group automorphism $\varphi$ with continuous inverse.
The rank of $d(y)$ over $F$ is $(n+1)n$. For every group Haar measure and
additive Haar measure, `PolarFiltration` holds at $y$ with the trace form
`lieTrace` scaled by $c$, the inverse image under $\varphi$ of the upper
unipotent subgroup, and the pullback of `unitaryWhittaker` for $\psi,c$.
The filtration criterion takes a volume identity and a normalized orbit
patch as inputs for the tests.
