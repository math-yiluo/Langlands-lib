# Coefficient choices under changes of principal lifts

Let \(L=K(\sqrt d)\) be a quadratic field extension of a number field.
Choose a nonempty finite family of distinct real places of \(K\) where
\(d\) remains nonsquare. Assume that the oriented components \(\xi_i\)
of a Hecke character \(\xi\) of \(L\) satisfy `IsChi` there. Write
\(C\) for `quadraticComplement`.

Fix a finite target index set \(H\), lifts \(x_k\in L^\times\), and
a map \(\pi:H\to J\). For a family \(c\) of finitely supported complex
coefficients on the finite rows, `quadraticSigns` replaces \(c_k\) by
\(-c_k\) precisely where \(e_k\) is true, for \(e:H\to\mathrm{Bool}\).
Write \(e c\) for this family. Each operation is involutive and the set
of all \(e c\) is finite.

## Reduction to sign patterns

Let \(T\) be any finite set of finite places of \(K\) and \(U\) a joint
neighbourhood of one in their completions. Change the lifts independently
to \(x_k b_k\), with \(b_k\in K^\times\) having finite tuple in \(U\).
For any set \(B\) of allowed coefficient families and predicate \(P\) on
the totals
\[
 M_x(c)(w,j)=\sum_{\pi(k)=j} c_k(w)/C(x_k),
\]
`quadraticChi_patterns_iff` gives
\[
 \bigl(\forall b\text{ allowed},\ \exists c\in B,\ P(M_{xb}(c))\bigr)
 \quad\Longleftrightarrow\quad
 \bigl(\forall e,\ \exists c\in B,\ P(M_x(e c))\bigr).
\]
Indeed `quadraticChi_values` gives the two possible multipliers. Using
the scalar from `quadraticChi_flip` or one independently at each index
realizes every sign pattern. By `quadraticTotals_signs` the signs move
from the denominators to the coefficients before summing over each fibre.

## Application to sampled orbital interpolation

Assume the following data for `quadraticChi_choices_iff`.

* \(J\) is finite. Its central tuples \(z_j\) are distinct, with imaginary
  coordinates zero and cone measures \(A\). The projected real Hilbert
  images of \(x_k\) are \(z_{\pi(k)}\).
* At a finite set \(S\) of finite places the open coordinate window \(W\)
  contains the coordinates of a tuple of local norm-one points. The
  section \(X\) projects to the regular global samples \(v\) in this window.
  The continuous local torus characters \(\theta_i\) satisfy
  \(C(X(v))^2=\prod_i\theta_i(v_i)\) on these samples.
* Use \(\xi_i\) both as the smooth auxiliary character and as the χ-data,
  the comparison parameters \(a,t,s\), non-norm representatives \(u_i\),
  Borel group structures and group Haar measures \(\mu_i\), measurable
  tori with measures \(dt_i\), and regular measures \(\nu\) satisfying
  `CompatibleOrbits` everywhere on the regular locus.

For fixed source coefficients \(p\), ask that for every allowed \(b\)
there be some \(c\in B\) and a nonzero rescaling \(Q\) of the regular rows
giving auxiliary interpolation with the changed lifts. This is equivalent
to the right side of the sign criterion with \(P(m)\) the equality, for
every finite row \(w\),
\[
 (p_{j,\epsilon}(w))_{j,\epsilon}
   =\operatorname{weights}\bigl(h_z,A,
      \operatorname{factors}(\mu,dt,\operatorname{realLambda}\circ a,t),
      m(w,\cdot)\bigr).
\]
By `quadraticChi_comparison_iff` the sampled square identity fixes the
local inverse restrictions, and `quadraticTorus_parameter` supplies the
local comparison for `quadratic_auxiliary_iff`. The latter removes \(Q\).

Finally assume \(\pi\) injective, each \(dt_i\) Haar, and a base family
\(c_0\) with \(P(M_x(c_0))\). `quadraticChi_orbit_iff` says that such
choices exist exactly when \(B\) contains the entire finite set
\(\{e c_0\}\). Nonvanishing of the real factors makes `weights` injective.
Each occupied fibre contains one index, so `quadraticTotals_injective`
recovers its coefficient. Thus \(e c=c_0\) forces \(c=e c_0\), and
applying each sign pattern twice proves sufficiency.
