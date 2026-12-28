# Orbital interpolation at individual finite tuples

Work over a number field with a nonsquare radicand and a nonempty finite
set of distinct real places where it remains nonsquare. At a finite set
of finite places use an open region \(W\) in the ambient norm-one
coordinates. Write \(w\) for any local norm-one tuple in this region,
including singular tuples. Each real test is paired with an ambient
Schwartz–Bruhat test of these finite coordinates. Interpolation requires a
common finite linear combination of regular global rows for each finite
list of pairs of tests.

Use distinct singular real tuples \(z_j\) indexed by a finite set \(J\),
Jordan measures \(A\), group Haar measures \(\mu\) and torus measures
\(dt\). Give each Jordan product \((j,e)\), with sign vector \(e\), a
finitely supported complex coefficient function \(p_{j,e}\) on the
finite tuples. A test at the finite places acts on this coefficient
function by `finiteDistribution`.

`finite_orbital_iff` treats ordinary rows `regular` with parameters \(L,t\)
and one finitely supported coefficient function \(c_j\) per target tuple.
It says that interpolation holds exactly when, for every \(w\),

\[
p_{j,e}(w)=c_j(w)\prod_i
\frac{\operatorname{sign}(e_i)\operatorname{factor}(\mu_i,dt_i,L_i,t_i)}
     {\operatorname{scale}(A_{j,i,e_i})}
\quad\text{for all }j,e.
\]

The proof applies `coupled_orbital_iff`. The required finite interpolation
holds by `interpolate_finiteDistribution` in `RealProductFiniteTests`.
`finiteDistribution_mul_iff` converts the remaining equalities on all tests
into pointwise equalities by injectivity and scalar linearity.

For `finite_genuine_iff`, take \(L_i=\mathrm{realLambda}(a_i)\), non-norm
representatives \(u_i\) and compatible regular quotient measures (`CompatibleOrbits`
with \(\mu_i,dt_i\)). Choose pairs \(\sigma(v)\) projecting to each real sample.
Allow a finite set \(H\) of prescribed pairs \(b_k\) projecting to \(z_{\pi(k)}\)
for any map \(\pi:H\to J\). Give each pair its own finitely supported
coefficient function \(c_k\). The same criterion holds with \(c_j(w)\)
replaced by

\[
\sum_{\pi(k)=j} c_k(w)\,\operatorname{weight}
     (\mathrm{genuine},\mathrm{roots}(b_k)).
\]

Indeed, `root_eq` and `read_transport` give a common unit at each
sample, which disappears by `coupled_equiv_iff`. `distribution_collect`
adds the weighted evaluations at each repeated projection. The map
`gather` does this addition on finitely supported coefficient functions.
By `finiteDistribution_gather` and `gather_apply` it commutes both with
testing and with evaluation at \(w\), so the ordinary criterion applies.
