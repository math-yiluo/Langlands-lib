# The special-spherical integral in the even orthogonal case

In `Langlands.Global.EvenOrthogonalSphericalIntegral` the group is
\(G=\mathrm{SO}_{2m+2}(d_u)\) over a p-adic field \(F\) with residue
cardinality \(q\). We use the namespace `Langlands.Global.EvenOrthogonalGroupScheme`.
The scalar is the value at the identity of the local intertwining integral
on the normalized spherical section. This is the scalar needed for the
finite-place part of Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups* (2013), §2.3, pp. 84–85. The measure uses
the normalization on p. 82 through `evenOrthogonalArthurMeasure`.

## The inducing character

Fix a standard Levi \(M\) for cuts without a wing and two labels \(\ell,\ell'\)
for the widened cuts. Write \(Q,R\) for their local parabolics. `leviBorel`
is the intersection \(B_M\) of the standard minimal parabolic with \(M\).
The minimal parabolic in the source is \(B_M N_Q\).

`IsSphericalDatum` specifies how to read \(t\in(\mathbf C^\times)^{m+1}\).
In the split case choose a root \(z^2=d_u\). The last coordinate belongs
to the line spanned by \(z e_{\rm mid}+e_{\rm mid'}\). On this line the
middle block \(A\) acts by \(A_{\rm mid,mid}+z A_{\rm mid',mid}\).
In the nonsplit case the binary torus is compact, so we take `none` and
set \(t_m=1\). The last order is then zero. For \(b\in B_M\), `torusOrders`
gives the vector \(o\) of these orders, using the orders of the first
\(m\) diagonal entries on the outer axes.

Let \(w_i=-\ell(i)\) on the first \(m+1\) axes. For each absolute root
\(\alpha=\epsilon_i-\epsilon_j\) or \(\epsilon_i+\epsilon_j\), \(i<j\),
set \(\sigma_\alpha=1\) if \(\alpha(w)\ge0\) and \(-1\) otherwise.
The case of equality selects the standard positive roots of \(M\).
`chamberRootOrder` computes \(D=\sum_\alpha\sigma_\alpha\alpha(o)\).
In the nonsplit case the two roots involving a given outer axis and the
last axis restrict to the same relative root. They contribute twice, as
required for its two-dimensional root space. In the standard chamber the
sum reduces to \(2\sum_{i=0}^m(m-i)o_i\).

Thus `chamberSatakeCharacter` on \(B_M\) gives
\[
 \theta(b)=\left(\prod_i t_i^{o_i}\right)q^{-D/2}
           =\chi_t(b)\delta_{B_M N_Q}^{1/2}(b).
\]
The character already includes the half modulus from the unipotent
radical of the source parabolic.

## The integral and its continuation

For a subgroup \(U\) and a self-dual ground measure, `HasSphericalChamberIntegral`
requires \(G(F)=B_M N_Q U\) and a function \(f\) satisfying
\(f(bnk)=\theta(b)\) for every such decomposition. This forces right
\(U\)-invariance and \(f(1)=1\). It also requires a function on
\((N_Q\cap N_R)\backslash N_R\) whose pullback equals \(f\) on every
representative. The quotient function must be integrable for Arthur's
measure, and its integral must equal the supplied complex value.

`chamberDeformation` replaces \(t_i\) by
\(t_i q^{-s(w_i-w'_i)}\), with \(w'_i=-\ell'(i)\). On a root positive
for \(Q\) and negative for \(R\) the pairing with \(w-w'\) is strictly
positive. Thus increasing \(\operatorname{Re}s\) decreases the modulus
of every moving coroot value. The last coordinate is unchanged.
Interchanging the labels negates the direction, so the reverse factor
at the **same** deformed character uses \(-s\).

`IsSphericalChamberFactor` is a relation on functions \(C:\mathbf C\to
\mathbf C\). It requires meromorphic normal form on the plane and analyticity
and agreement with the absolutely convergent integral on some right
half-plane. At a pole the zero assigned by normal form has no interpretation
as an integral value. Products of the continuations at singular parameters
must be read as meromorphic germs.

The raw relations take the compact and binary-axis choice as arguments.
Applications supply `IsSphericalDatum` and a suitable special compact.
This module gives definitions only. Existence of a continuation and the
comparison of the two-way product with normalizing factors are further
assertions.
