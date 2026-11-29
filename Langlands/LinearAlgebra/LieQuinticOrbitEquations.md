# Two Lie algebra equations for a cyclic quintic orbit

`Langlands.Lie.LieQuinticOrbitEquationsStatement` isolates the equation-solving part of Proposition 6.24 in Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, §6.8, printed pp. 390–393. Let `k` have characteristic zero and let `L/k` be cyclic of degree five. Assume every element of `k` has a square root and a cube root. Let `τ` generate the Galois group and let `σ` be a `τ`-semilinear bracket-preserving bijection of a finite-dimensional `L`-Lie algebra. Let `B` be a symmetric invariant `L`-bilinear form. The goal is to find a nonzero `y` satisfying a specified predicate and the two equations

\[
B(y,\sigma y)=0,\qquad B(\sigma y,[y,\sigma^2 y])=0.
\]

The predicate allows the geometric argument to supply actual root vectors. The first subspace consists of vectors satisfying the predicate and has dimension at least four over `L`. If a nonzero `z` satisfies the predicate and only the first equation, the second subspace `W` has dimension at least six over `L`. Each `s` in `W` and each vector `z + t • s` satisfy the predicate. The pairings `B(z, σ s)` and `B(s, σ s)` and the brackets `[z, s]` and `[z, σ s]` vanish, as in (6.66).

`lieQuinticOrbitEquations` treats an `L`-valued quadratic map as five quadratic forms in `k`-coordinates. The common-zero lemma gives the first vector `z`. For the second step, (6.68) cuts out the kernel of a map from `W` into `L²`. This kernel has dimension at least four over `L`, or at least twenty over `k`. The same common-zero lemma solves (6.69) there for a nonzero `s`. If `s` already satisfies the second orbit equation, it supplies the witness. Otherwise invariance and the bracket conditions reduce the second orbit equation for `z + t • s` to its constant term and a multiple of `t τ(t) τ²(t)`. Surjectivity of this product cancels the constant term. If `z + t • s` were zero, `[z, σ z]` would vanish by `[z, σ s] = 0`, forcing the constant term to vanish by invariance.
