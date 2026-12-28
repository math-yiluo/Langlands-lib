# Finite choices of auxiliary coefficients under changes of lifts

Let \(\psi\) be a Hecke character of a number field \(K\) and choose
a finite nonempty family \(r\) of distinct real places where \(d\in K\)
is nonsquare. Use the local norm pullbacks \(\rho_i\) of `heckeReal`
and the product \(C\) of `heckeComplement` on all remaining places.
For a map \(\pi:H\to J\) from a finite set, `heckeTotals` sends lifts
\(y_k\in K[\sqrt d]^\times\) and finitely supported coefficient functions
\(c_k\) on the finite-place rows to
\[
 M(y,c)(w,j)=\sum_{\pi(k)=j}\frac{c_k(w)}{C(y_k)} .
\]
In particular `heckeTotals_mass` gives the unweighted sums of the original
coefficients when the inputs are compensated using `heckeMass`.

## A finite set of choices

Fix lifts \(x_k\), a finite set \(T\) of finite places and a finite set
\(B\) of possible coefficient families. Each \(y_k\) ranges independently
over `heckeFibre ψ T (x k)`. This fixes the global Hilbert image and the
Hecke factors and absolute values of the norm on \(T\). Suppose some
\(\rho_i\) is nontrivial. Then `heckeTotals_finite_iff` proves
\[
 (\forall y,\ \exists c\in B,\ M(y,c)=m)
 \quad\Longleftrightarrow\quad 0\in B\ \text{and}\ m=0 .
\]
The choice of \(c\) may depend on the entire tuple \(y\).

Here is the argument from `exists_heckeFibre_avoid`. Induct on a subset
of indices on which the chosen family is required to vanish. To add \(k\),
fix all the other lifts. For each \(c\in B\) with \(c_k\ne0\), at most one
value of \(C(y_k)\) can give the prescribed totals. Indeed, subtracting
two such equalities at \(j=\pi(k)\) and at a row where \(c_k(w)\ne0\)
cancels every other term. Choose a new lift at \(k\) avoiding all these
finitely many values. The induction hypothesis there provides a family
which must now vanish at \(k\) too. Restoring the old lift at \(k\) leaves
its totals unchanged. Taking the entire index set proves the assertion,
including when different lifts project to the same point.

## Orbital interpolation

For the application also assume \(d\) nonsquare in \(K\). Use an open
window \(W\) in the quadratic coordinates at a finite set \(S\) of finite
places, independent of \(T\). Use the finite-coordinate Schwartz–Bruhat
tests of `finiteTest`. Take an injectively indexed finite family \(z_j\)
of real torus tuples with all imaginary parts zero and choose the Jordan
measures \(A\) of `Measures`. Require that the real projection of the
Hilbert image of \(x_k\) is \(z_{\pi(k)}\). The section \(X\) on the regular
global samples must also project to the given samples after the Hilbert map.

At the real places choose non-norm representatives \(u_i\), group Haar
measures \(\mu_i\), torus measures \(dt_i\), and regular quotient measures
compatible with these in the sense of `CompatibleOrbits`. Use the real
scales \(a,t,s\), characters satisfying `IsChi`, and torus characters
whose pullbacks under the Hilbert map cancel `rootParameter`. The smooth
auxiliary characters are supplied by `smoothHeckeReal`.

`hecke_auxiliary_iff` applies `finite_auxiliary_iff` for any unit-valued
regular row multiplier \(Q\). By `principal_weight` the section weight
is one, and by `hecke_product` the comparison character is \(C(y_k)^{-1}\).
Thus auxiliary interpolation for the prescribed Jordan coefficients \(p\)
and the auxiliary family \(c\) is equivalent to
\[
 p_{j,e}(w)=\operatorname{weights}_{z,A}
       \bigl(\operatorname{factors}(\mu,dt,\operatorname{realLambda}\circ a,t),
             M(y,c)(w,-)\bigr)(j,e)
\]
at every row and sign tuple. Interpolation means that each finite family
of tests admits a common finite linear combination of the regular rows
realizing the prescribed values.

* If all selected pullbacks are trivial, `trivial_hecke_choices_iff`
  allows arbitrary \(B\). Interpolation for every admissible \(y\) with
  some \(c\in B\) and some \(Q\) amounts to the displayed equation for
  a single \(c\in B\) with ordinary fibre sums, since \(C=1\).
* If some pullback is nontrivial, assume also the torus measures are Haar
  and \(B\) is finite. `finite_hecke_choices_iff` gives the exact condition
  \(0\in B\) and \(p=0\), even allowing \(Q\) to vary with the lifts.
  Indeed `real_factor_ne_zero` makes `weights` injective, so the totals
  must be the same at every lift. The finite choice result forces these
  totals to vanish. Conversely the zero coefficients suffice.
