# Recovering the real χ-datum from the torus character

Let \(e\) be a real nonsquare, \(E=\mathbb R(\sqrt e)\) and \(T\) its
norm-one torus on real points. The continuous homomorphism `realPolar`
is \(p:E^\times\to T\) given in `complexCoordinates` by \(y\mapsto y/|y|\).
It uses `realChi` and the inverse coordinate map. The complex norm formula
places its values in \(T\), and the circle coordinates `realTorusCircle`
show that it fixes \(T\). It kills every positive real scalar.

For a continuous character \(\theta:T\to\mathbb C^\times\), the character
`polarCharacter` is
\[
  \eta_\theta(y)=\theta(p(y))^{-1}.
\]
Its inverse restriction is \(\theta\). More generally, `polarCharacter_iff`
identifies it among all multiplicative characters by this inverse restriction
and triviality on positive real scalars. The proof factors \(y\) as \(p(y)\)
times a positive real scalar.

`polarCharacter_isChi_iff` proves that \(\eta_\theta\) is a χ-datum
exactly when \(\theta(-1)=-1\), using `realScalar_isChi` for sufficiency.
For a continuous χ-datum \(\eta\), `polarCharacter_unique` proves
\[
  \big(\forall y,\ \eta(y)^2\theta(y/\bar y)=1\big)
  \quad\Longleftrightarrow\quad \eta=\eta_\theta .
\]
Indeed, `continuousComparison_iff` identifies the required inverse restriction.
By `isChi_iff_oddAngular` the character is an odd power of `realChi`, hence
unchanged by \(p\). Thus `existsUnique_realChi_iff` gives the central sign
as the exact condition for a unique continuous χ-datum making the comparison.

## Arithmetic consequences

Let \(L=K(\sqrt d)\) be a quadratic field over a number field. Take a finite
family \(r\) of distinct real places of \(K\) where \(d\) is nonsquare,
and a continuous torus character \(\theta_i\) at each.

* For a nonempty family and a Hecke character \(\xi\) of \(L\),
  `quadraticSampleComparison_polar_iff` characterizes the squared comparison
  on **all** principal lifts of the regular samples with finite coordinates
  in \(W\). Here \(W\) is a neighbourhood of the coordinates of some tuple
  of local torus points at a finite set of finite places of \(K\).
  The comparison uses `quadraticComplement`, including the unselected
  infinite places. It holds exactly when each oriented component of \(\xi\)
  equals \(\eta_{\theta_i}\). Apply `quadraticSampleComparison_iff` and
  then `polarCharacter_iff` place by place. This assertion needs no central
  sign hypothesis.
* If \(K\) is totally real and \(r\) exhausts its real places,
  `exists_quadraticTorus_iff` says that every \(\theta_i(-1)=-1\) if and
  only if one Hecke character \(\psi\) of \(L\) has real components satisfying
  `IsChi`, inverse restrictions \(\theta_i\), and, for every \(y\in L^\times\),
  \[
     \left(\prod_{v\text{ finite}}\psi_v(y)\right)^2
        =\prod_i \theta_i\big((\operatorname{hilbertMap}(y))_i\big).
  \]
  The proof applies `exists_quadraticChi_finite` to the polar characters.
  Necessity follows from `quadraticTorus_minusOne`. This criterion concerns
  existence of a global character with the stated properties.
