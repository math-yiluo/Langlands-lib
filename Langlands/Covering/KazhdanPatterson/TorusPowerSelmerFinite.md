# Finiteness of torus power Selmer classes

Let \(K\) be a number field, \(n \neq 0\) a natural number, \(S\) a finite set of finite places
of \(K\), \(c \in \mathbb Z\) and \(r \in \mathbb N\), and put \(m = r - 1 + 2rc\). Let \(P\) be
the subgroup of \(n\)-th powers of \(K^\times\). The subgroup
`torusScalarPowerSubgroup (U := Kˣ) c n r` of \((K^\times)^r\) (module
`KPTorusCenterDecomposition`) consists of the tuples \(t\) for which some \(\delta \in K^\times\)
has \(\delta^m \in P\) and \(t_j/\delta \in P\) for all \(j\); that is, the tuples
\(\delta \cdot s^n\) with \(\delta^m\) an \(n\)-th power.

## Result

`finite_image_mk_torusScalarPowerSubgroup`: the tuples \(t \in (K^\times)^r\) with
\[
t_i / t_j \in \mathrm{powerSelmer}(K, n, S) \quad\text{and}\quad t_i^m \in \mathrm{powerSelmer}(K, n, S)
\qquad\text{for all } i, j
\]
have finite image in \((K^\times)^r / \mathrm{torusScalarPowerSubgroup}\). Here
`powerSelmer K n S` (module `PowerSelmerFinite`) is the group of \(a \in K^\times\) with
\(n \mid v(a)\) at every finite place \(v \notin S\).

## Proof

Let \(A\) be the image of `powerSelmer K n S` in \(K^\times/P\); it is finite by
`finite_map_powerSelmer`. Consider
\[
\Psi(t) = \bigl((i, j) \mapsto [t_i/t_j],\ i \mapsto [t_i^m]\bigr)
\in (K^\times/P)^{r \times r} \times (K^\times/P)^r .
\]
On the tuples of the statement, \(\Psi\) takes values in the finite set \(A^{r\times r} \times A^r\).
If \(\Psi(t) = \Psi(t')\), then \(s = t^{-1} t'\) satisfies \(s_i/s_j \in P\) and \(s_i^m \in P\)
for all \(i, j\). Hence \(s\) lies in `torusScalarPowerSubgroup`, with \(\delta = s_{i_0}\) for any
index \(i_0\), or \(\delta = 1\) when \(r = 0\). So the class of \(t\) is determined by
\(\Psi(t)\). The proof chooses a preimage of each value of \(\Psi\) (`Function.invFunOn`), and the
image of the tuples of the statement is the image of a finite set of values.
