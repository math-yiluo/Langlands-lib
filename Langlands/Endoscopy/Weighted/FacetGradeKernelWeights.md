# Detecting the kernel with one toral vector

The argument uses a Galois invariant integral direction \(c\) and a rational
cocharacter \(\nu\) realizing it in the apartment. `Displacement.Toral`
specifies a rational Lie vector \(Z\) whose scalar extension has toral
coordinate \(c\) cast to the splitting field and zero root coordinates.
`exists_toral` descends this vector using invariance and the tangent action
in the chart. Integral values put \(Z\) in every depth-zero lattice.

In chart coordinates \(\operatorname{ad} Z\) is zero on the torus and
multiplies the coordinate of root \(\alpha\) by \(c(\alpha)\). The support
description for \(\nu\)-weight spaces therefore gives \([Z,X]=mX\) for
weight \(m\). The same support description proves `on_weights`. Write a
lattice vector as a finite sum of rational weight vectors. Each coordinate
can occur in only one summand, so every summand satisfies the original
lattice bounds.

For a vector \(X\) of weight \(m\), equivariance of the bracket gives
\[
  (\operatorname{ad} Z-m)(gX-X)=-[gZ-Z,gX].
\]
Suppose \(gZ-Z\) has strict depth zero at \(v\) and \(gX\) has depth at
least \(d\) there. By `strictLatticeBracket` the right side has strict
depth \(d\). On each coordinate of weight \(n\ne m\) the operator on the
left multiplies by \(n-m\). When \(X\ne0\), the weight \(m\) occurs among
zero and the root weights. Separation modulo the residue characteristic
makes \(n-m\) a valuation unit. Thus `strict_from_same_weight` reduces
the strict bound on \(gX-X\) to its coordinates of weight \(m\).

In `toral_detects`, \(g\) fixes \(v\) and belongs to the grade kernel at
\(v'\), where the root values have changed by \(\delta c(\alpha)\).
A vector of weight \(m\) and depth at least \(d\) at \(v\) has depth at
least \(d+\delta m\) at \(v'\). The kernel condition there gives exactly
the missing strict bounds on the weight \(m\) coordinates at \(v\).
Applying the displacement criterion on all weights proves that \(g\) lies
in the grade kernel at \(v\) if \(gZ-Z\) has strict depth zero there.
The converse follows by testing the kernel condition on \(Z\).
