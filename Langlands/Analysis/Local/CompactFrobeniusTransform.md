# The Frobenius transform of an equivariant family in \(L^2\) of a compact group

This module is the measure-theoretic core of Frobenius reciprocity for representations
induced from a compact group. It is stated abstractly, with no reductive group involved.

## Setting

- \(K\) is a compact, second countable topological group with its Borel σ-algebra.
- \(\mu\) is a probability measure on \(K\) that is both left and right invariant.
  For a compact group the normalized Haar measure is such a measure.
- \(E\) is a complex Banach space.
- \(\tau\colon K\to M_d(\mathbb C)\) is a monoid homomorphism (a matrix representation)
  that is continuous.
- \(f=(f_1,\dots,f_d)\) is a family of classes in \(L^2(K,\mu;E)\).

## Definitions

- `integrand μ τ f x k` is \(\sum_j (\tau(k)x)_j\,f_j(k)\) for \(x\in\mathbb C^d\).
  It is integrable, since the coefficients are continuous on the compact group and
  \(L^2\subseteq L^1\) for a finite measure (`integrable_integrand`).
- `frobenius μ τ hτ f` is the linear map \(\mathbb C^d\to E\),
  \[
    x\longmapsto \int_K \sum_j (\tau(k)x)_j\,f_j(k)\,d\mu(k)
  \]
  (`frobenius_apply`). It is additive and homogeneous in the family \(f\)
  (`frobenius_add`, `frobenius_smul`).

Think of \(F(x)=\sum_j x_j f_j\) as a linear map from \(\mathbb C^d\) to \(L^2(K;E)\).
The integrand at \(k\) is \(F(\tau(k)x)(k)\). An \(L^2\) class has no value at the identity, so
the transform averages this integrand over \(K\) instead.

For a \(\tau\)-equivariant family (the hypothesis of `ae_eq_frobenius` below) the transform
is the value at the identity of a continuous representative. By `ae_eq_frobenius`, \(F(x)\)
agrees almost everywhere with the continuous function
\(y\mapsto\mathrm{frobenius}(\tau(y^{-1})x)\), whose value at \(y=1\) is
\(\mathrm{frobenius}(x)\). Apply `ae_eq_frobenius` to the finitely many standard basis
vectors and intersect the resulting full-measure sets. On that set, for every \(x\), the
integrand at \(k\) equals \(\mathrm{frobenius}(\tau(k^{-1})\tau(k)x)=\mathrm{frobenius}(x)\).
So the integrand agrees almost everywhere with the constant \(\mathrm{frobenius}(x)\). This
remark follows from the module's theorems and is not stated separately in Lean.

The integrand need not be constant pointwise. Take \(K\) the circle, \(E=\mathbb C\), \(d=1\)
and \(\tau\) trivial. A representative \(f_1\) with \(f_1(1)=0\) and \(f_1=1\) elsewhere
satisfies the equivariance hypothesis and is nonconstant. Without equivariance the transform
can also differ from the value at the identity of a continuous representative: \(f_1(z)=z\)
with trivial \(\tau\) has transform \(0\) and value \(1\) at the identity.

## Main results

- `frobenius_mulVec`, covariance. Fix \(m\in K\) and a continuous linear map \(A\colon E\to E\).
  If \(f_j(y m^{-1})=A\,f_j(y)\) for almost every \(y\) and every \(j\), then
  \(\mathrm{frobenius}(\tau(m)x)=A\,\mathrm{frobenius}(x)\).
  Proof: \(\tau(k)\tau(m)=\tau(km)\). Substitute \(k\mapsto k m^{-1}\) using right invariance
  of \(\mu\), then move \(A\) out of the Bochner integral.
- `ae_eq_frobenius`, recovery. Suppose that for all \(k\) and \(x\),
  \(\sum_j(\tau(k)x)_j f_j=\sum_j x_j f_j(k^{-1}\,\cdot)\) almost everywhere, i.e. \(F\) is
  \(\tau\)-equivariant for left translation. Then for almost every \(y\),
  \[
    \sum_j x_j f_j(y)=\mathrm{frobenius}\bigl(\tau(y^{-1})x\bigr).
  \]
  Proof: for each fixed \(k\), left invariance turns the hypothesis into
  \(\Phi(k,y)=g(y)\) for almost every \(y\), where
  \(\Phi(k,y)=\sum_j(\tau(k)x)_j f_j(ky)\) and \(g(y)=\sum_j x_j f_j(y)\).
  The set \(\{\Phi(k,y)=g(y)\}\subseteq K\times K\) is measurable, so the quantifiers can be
  exchanged (`Measure.ae_ae_comm`). Hence for almost every \(y\), \(\Phi(k,y)=g(y)\) for almost
  every \(k\). Integrating in \(k\) and substituting \(k\mapsto k y^{-1}\) (right invariance)
  gives the transform at \(\tau(y^{-1})x\).
- `eq_zero_of_frobenius_eq_zero`, injectivity. Under the same equivariance hypothesis, if the
  transform is zero then every \(f_i\) is zero in \(L^2\). Apply `ae_eq_frobenius` to the
  standard basis vector \(x=e_i\).

## Use

`Langlands.Representation.RealReductive.InductionFrobenius` applies the transform with
\(K\) the maximal compact subgroup of a real reductive group and \(E\) the space of a Hilbert
representation \(\sigma\) of \(M\). There the family is \(f_j=T(e_j)\) for a \(K\)-intertwiner
\(T\) into the compact picture of a normalized induced representation. Covariance makes the
transform a \(K\cap M\)-intertwiner into \(\sigma\), and injectivity bounds the
intertwiner spaces. This is the Frobenius reciprocity argument in Knapp,
*Representation Theory of Semisimple Groups* (1986), proof of Proposition 8.4, printed
p. 207.
