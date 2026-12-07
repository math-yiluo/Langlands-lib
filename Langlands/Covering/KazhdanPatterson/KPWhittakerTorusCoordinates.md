# The simple intertwiner in torus evaluation coordinates

Let \(P\) be a genuine principal series datum of the Kazhdan–Patterson
cover. It consists of a maximal commutative subgroup of the covered
torus \(\tilde T\) and a genuine continuous character of it. The
inducing representation of \(\tilde T\) is the smooth induction of that
character from the subgroup. For \(b\in\tilde T\), `KPPrincipalSeriesCharacter.torusEvaluation`
is the linear form on that inducing space given by evaluation at \(b\).

`KPPrincipalSeriesCharacter.scalarValue_torusEvaluation` restates the
torus equivariance of the scalar model in these coordinates. Let \(f\) be
a vector of the principal series and \(\delta^{1/2}\) the torus half
modulus `kpTorusHalfModulus`. Then the scalar value of \(f\) at \(bx\) is
\(\delta^{1/2}(b)\) times the evaluation at \(b\) of the vector value
\(f(x)\).

## The simple intertwining integral

Let \(g\) lift the simple transposition \(s_i\). Let \(Q\) be the Weyl
twist of \(P\) by \(g\), and let \(b'\) be the conjugate torus element
`torusPermutationConj σ hg b`. Fix an additive Haar measure \(\mu_F\) on
\(F\). The theorem `kpSimpleIntertwiningIntegral_torusEvaluation` takes
an intertwiner \(I\) from the principal series of \(P\) to that of \(Q\)
satisfying the scalar integral formula `HasKPIntertwiningIntegral` for
the inversion measure `kpInversionMeasure`. Let \(u_i\) be the simple
upper root lift `kpWhittakerSimpleRoot`. For every \(f\) and \(x\), the
function
\[
a(t)=\operatorname{ev}_{b'}\bigl(f(g^{-1}u_i(t)x)\bigr)
\]
is \(\mu_F\)-integrable, and
\(\operatorname{ev}_b\bigl((If)(x)\bigr)=\int_F a(t)\,d\mu_F(t)\).

The proof writes the torus coordinates of \(b\) as \((t_1,\dots,t_{r+1})\)
and sets \(d=t_i^{-1}t_{i+1}\). Conjugating the covered root element by
\(b\) gives the identity
\(g^{-1}u_i(y)\,bx=b'\,g^{-1}u_i(dy)\,x\). The scalar integral formula
at \(bx\) therefore becomes \(\delta^{1/2}(b')\) times the integral of
\(a(dy)\). The substitution \(y\mapsto dy\) contributes \(|d|^{-1}\).
This factor is exactly \(\delta^{1/2}(b)/\delta^{1/2}(b')\), so the Haar
scaling cancels the two half moduli. Integrability transfers in the same
way.

## The truncated Jacquet integral

Let \(w\) lift the reversal permutation, \(U\) be the split Whittaker
subgroup and \(\theta\) the smooth Whittaker character of
\(\psi\). Let \(\mu\) be a left-invariant measure on \(U\) that is
finite on compact sets, and \(K\) a compact open subgroup of \(U\)
containing the support of \(q\mapsto f(w^{-1}q)\). Assume that
\(\mu_F(\{0\})=0\). Then
`kpTruncatedJacquetIntegral_simpleIntertwining` states that the
truncated Jacquet integral of \(If\) over \(K\) against
\(\operatorname{ev}_b\) equals
\[
\int_F \mathbf 1_K\bigl(u_{\operatorname{rev}(i)}(t^{-1})\bigr)\,
\psi(t^{-1})\int_U \theta(q^{-1})\,
\operatorname{ev}_{b'}\bigl(\gamma_t\cdot f(w^{-1}q)\bigr)\,d\mu(q)\,
d\mu_F(t).
\]
Here \(\gamma_t\) is the covered Gauss diagonal
`kpSimpleWhittakerGaussFactor` acting on the inducing space, and the
integrand is zero at \(t=0\). The proof applies the torus-coordinate
integral formula at \(w^{-1}q\) for every \(q\). It then uses
`setIntegral_integral_kpRankOneJacquetIntegrand` from
`KPWhittakerRankOneIntegral` for the evaluation at \(b'\). That theorem
interchanges the two integrals over the compact cutoff and evaluates the
inner integral.

## Provenance

The rank-one formula is derived from the simple-root Whittaker
calculation in the proof of Lemma I.3.3 of Kazhdan and Patterson,
*Metaplectic forms* (1984), §I.3, printed pp. 80–83. There the
intertwining integral is evaluated against the Whittaker functional
in coordinates on the torus. The Lean proof uses the scalar integral
formula of the simple intertwiner, the covered conjugation of root
elements by the torus, and the finite-fiber integration over the
truncated open cell.
