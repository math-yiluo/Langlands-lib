# The family of real normalizing factors \(\rho(\pi_\lambda:\Lambda,\tilde P')\)

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4,
printed pp. 1067–1070 (source `moeglin-waldspurger-2016-twisted-stabilization-2`).

## The source

Let \(\tilde M\) be a Levi space of \(\tilde G\) over \(\mathbb R\) and \(\tilde\pi\) an
\(\omega\)-representation of \(\tilde M(\mathbb R)\). As in IX.5.1, MW assume that \(\pi\) is a
subrepresentation of an induced representation \(\mathrm{Ind}^M_S(\sigma_{\lambda_0})\), where
\(S\in\mathcal P^M(R)\), \(\sigma\) is a discrete series representation of \(R(\mathbb R)\) and
\(\omega_\sigma=1\) on \(A_R\). They take an elliptic maximal torus \(T\) of \(R\). For a root
\(\beta\in\Sigma(T)\) the coroot \(\check\beta\) restricts to an element \(\check\beta_{\tilde M}\in\mathcal A_{\tilde M}\),
and \(\check\Sigma_\star(\mathcal A_{\tilde M})\) is the set of these restrictions that are nonzero.
For \(\check\alpha\in\check\Sigma_\star(\mathcal A_{\tilde M})\) the set \(E_{\check\alpha}(\pi)\) consists of the
real roots \(\beta\) with \(\check\beta_{\tilde M}=\check\alpha\). For \(e=\beta\in E_{\check\alpha}(\pi)\) MW write
\(\mu(e)=\langle\lambda_0,\check\beta\rangle\), an imaginary number, and \(\epsilon(e)\in\{\pm1\}\), so
that the function of IX.5.1 is
\[
\rho_e(\pi_\lambda)=\Gamma_0(\mu(e)+\langle\lambda,\check\alpha\rangle)^{\epsilon(e)},\qquad
\lambda\in\mathcal A^*_{\tilde M,\mathbb C},
\]
with \(\Gamma_0(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)^{-1}\). They put
\(\rho_{\check\alpha}(\pi_\lambda)=\prod_{e\in E_{\check\alpha}(\pi)}\rho_e(\pi_\lambda)\). The map \(e\mapsto-e\) is a
bijection of \(E_{-\check\alpha}(\pi)\) onto \(E_{\check\alpha}(\pi)\) with \(\mu(-e)=-\mu(e)\) and
\(\epsilon(-e)=\epsilon(e)\).

For \(\tilde P,\tilde P'\in\mathcal P(\tilde M)\), the set \(\check\Sigma_{\star,P'|P}(\mathcal A_{\tilde M})\) is
defined as in IX.5.1 (printed p. 1063), where \(\Sigma_{P'|P}(T)\) is the set of roots in the
unipotent radical of \(P\) and not in that of \(P'\). MW's formulas are

* (1) \(\rho_{P'|P}(\pi_\lambda)=\prod_{\check\alpha\in\check\Sigma_{\star,P'|P}(\mathcal A_{\tilde M})}\rho_{\check\alpha}(\pi_\lambda)\);
* (2) for \(\tilde P\) fixed and \(\Lambda\in i\mathcal A^*_{\tilde M}\),
  \[
  \rho(\pi_\lambda:\Lambda,\tilde P')=\rho_{P|P'}(\pi_\lambda)\rho_{P|P'}(\pi_{\lambda+\Lambda/2})^{-1}
  \rho_{P'|P}(\pi_{\lambda+\Lambda/2})^{-1}\rho_{P'|P}(\pi_{\lambda+\Lambda}).
  \]

The family \((\rho(\pi_\lambda:\Lambda,\tilde P'))_{\tilde P'}\) is a \((\tilde G,\tilde M)\)-family, and
\(M(\pi_\lambda;\Lambda,\tilde P')=\rho(\pi_\lambda:\Lambda,\tilde P')M^{rat}(\pi_\lambda;\Lambda,\tilde P')\). MW
apply corollary 6.5 of their reference [2] to get
\(M^{\tilde G}_{\tilde M}(\pi_\lambda)=\sum_{\tilde L}\rho^{\tilde L}_{\tilde M}(\pi_\lambda)M^{rat,\tilde G}_{\tilde L}(\pi_\lambda)\)
and their formula (3) for the weighted characters.

To compute \(\rho^{\tilde G}_{\tilde M}(\pi_\lambda)\), MW put
\(c_{\check\alpha}(\pi_\lambda;\Lambda)=\rho_{-\check\alpha}(\pi_\lambda)\rho_{\check\alpha}(\pi_{\lambda+\Lambda/2})^{-1}
\rho_{-\check\alpha}(\pi_{\lambda+\Lambda/2})^{-1}\rho_{\check\alpha}(\pi_{\lambda+\Lambda})\) and, for
\(e\in E_{\check\alpha}(\pi)\) and \(\lambda\) fixed,
\[
c_e(s)=\Gamma_0(-x)^{\epsilon}\,\Gamma_0(x+s/2)^{-\epsilon}\,\Gamma_0(-x-s/2)^{-\epsilon}\,
\Gamma_0(x+s)^{\epsilon},\qquad x=\mu(e)+\langle\lambda,\check\alpha\rangle,\ \epsilon=\epsilon(e).
\]
Then \(c_{\check\alpha}(\pi_\lambda;\Lambda)=\prod_{e\in E_{\check\alpha}(\pi)}c_e(\langle\Lambda,\check\alpha\rangle)\) and
\(\rho(\pi_\lambda:\Lambda,\tilde P')=\prod_{\check\alpha\in\check\Sigma_{\star,P'|P}(\mathcal A_{\tilde M})}c_{\check\alpha}(\pi_\lambda;\Lambda)\).
With
\[
\Gamma_1(s)=\frac14\Big(\frac{\Gamma'(s/2)}{\Gamma(s/2)}+\frac{\Gamma'(-s/2)}{\Gamma(-s/2)}
-\frac{\Gamma'((1+s)/2)}{\Gamma((1+s)/2)}-\frac{\Gamma'((1-s)/2)}{\Gamma((1-s)/2)}\Big)
\]
MW compute \(c_e'(0)=\epsilon(e)\Gamma_1(\mu(e)+\langle\lambda,\check\alpha\rangle)\). From lemma 7.1 of
their reference [3] they obtain formula (4):
\[
\rho^{\tilde G}_{\tilde M}(\pi_\lambda)=\sum_{\underline{\check\alpha}\in\mathcal J^{\tilde G}_{\tilde M}}m(\underline{\check\alpha})
\prod_{i=1}^n\sum_{e\in E_{\check\alpha_i}(\pi)}\epsilon(e)\Gamma_1(\mu(e)+\langle\lambda,\check\alpha_i\rangle).
\]
Here \(\mathcal J^{\tilde G}_{\tilde M}\) is the set of sets \(\{\check\alpha_1,\dots,\check\alpha_n\}\) of
\(n=a_{\tilde M}-a_{\tilde G}\) linearly independent elements of \(\check\Sigma_\star(\mathcal A_{\tilde M})\) that are
positive for \(\tilde P\). The number \(m(\underline{\check\alpha})\) is the volume of the quotient of
\(\mathcal A^{\tilde G}_{\tilde M}\) by the lattice spanned by the \(\check\alpha_i\).

## The module

The module imports `Langlands.Stabilization.Local.Archimedean.RationalNormalization` for
`gammaZero` (\(\Gamma_0\)) and `realRootRho N s = gammaZero s ^ ((-1 : ℤ) ^ N)`
(\(\Gamma_0(s)^{\epsilon}\) with \(\epsilon=(-1)^N\)). It also imports
`Langlands.TraceFormula.Ordinary.OutsideRootFactors`, whose `rootProduct`, `wallProduct`,
`rootLimits` and `coefficient_rootProduct` treat products of rank-one factors.

The model is the real root-space model of `Langlands.GMFamily`. The space \(\mathcal A_{\tilde M}\) is
a subspace `a` of a finite-dimensional real inner product space `E`, and `R : Finset E` is a root set
(`IsRootSet R`) for which `a` is a Levi space (`IsLeviSpace R a`). A chamber, standing for
\(\tilde P'\in\mathcal P(\tilde M)\), is recorded as its set `S` of positive roots. A family is a
`Family a`, a function of `S` and of `Λ : StrongDual ℝ a`. Here `Λ` stands for the imaginary
parameter \(i\Lambda\).

The roots of `R` are vectors of `E`, the inner product identifying `E` with its dual, as in the
Library's `GMFamilies` (whose `restrictedRoot a e` is the orthogonal projection of `e` to `a`).
The coroot of a root \(e\) is then the vector \(\check e=2e/\langle e,e\rangle\), and MW's
\(\check\alpha=\check e_{\tilde M}\) is its orthogonal projection to `a`, the vector
`restrictedCoroot a e = restrictedRoot a ((2 / ⟪e, e⟫) • e)`. So
\(\langle i\Lambda,\check e_{\tilde M}\rangle\) is `I * Λ (restrictedCoroot a e)`, which equals
\(i\,(2/\langle e,e\rangle)\,\Lambda(e|_a)\) with \(e|_a\) = `restrictedRoot a e`. The coroot
scale matters here: \(\theta_P\) depends only on the rays of the vectors it uses, but the
argument of \(c_e\) does not. For the split \(SL_2\) of the Library (`OutsideSplitChamber`, roots
\(\pm2\) in a coordinate where the positive coroot is \(1\)), `restrictedRoot` gives \(2\) and
`restrictedCoroot` gives \(1\), the vector that MW pair with \(\Lambda\).

The finite set `T` stands for the real roots \(e\) with nonzero restriction that are positive for
\(\tilde P\), the union of the \(E_{\check\alpha}(\pi)\) over the \(\check\alpha\) positive for \(\tilde P\). Such
a root lies in \(\Sigma_{P'|P}\) exactly when it is not positive for \(\tilde P'\), that is
`e ∉ S`. The integers `N e` give \(\epsilon(e)=(-1)^{N e}\), and the numbers `x e` are
\(x_e=\mu(e)+\langle\lambda,\check e_{\tilde M}\rangle\) for the fixed \(\lambda\).

Definitions:

* `gammaOne s` is \(\Gamma_1(s)\), written with Mathlib's `Complex.digamma` (\(\Gamma'/\Gamma\)).
* `rhoCorrection N x s` is \(c_e(s)\) with \(\epsilon=(-1)^N\).
* `restrictedCoroot a e` is the restricted coroot \(\check e_{\tilde M}\), described above.
* `rhoForward a T N x S Λ` is the product of
  `realRootRho (N e) (x e + I * Λ (restrictedCoroot a e))` over the `e ∈ T` with `e ∉ S`. By (1)
  this is \(\rho_{P'|P}(\pi_{\lambda+i\Lambda})\).
* `rhoBackward a T N x S Λ` is the same product of
  `realRootRho (N e) (-(x e + I * Λ (restrictedCoroot a e)))`, the values
  \(\rho_{-e}(\pi_{\lambda+i\Lambda})\). Through the bijection \(e\mapsto-e\) it is
  \(\rho_{P|P'}(\pi_{\lambda+i\Lambda})\).
* `rhoChambers a T N x` is the family
  `S, Λ ↦ rhoBackward … S 0 * (rhoBackward … S ((2⁻¹ : ℝ) • Λ))⁻¹ * (rhoForward … S ((2⁻¹ : ℝ) • Λ))⁻¹ * rhoForward … S Λ`,
  that is MW's (2) at \(i\Lambda\).
* `rhoLeviValue R a T N x L` is the sum, over the subsets `J` of the roots of `T` that vanish on
  `L` (`T ∩ subsystem R L`), of
  \(\prod_{e\in J} i\,(2/\langle e,e\rangle)\,\epsilon(e)\Gamma_1(x_e)\) times
  `coefficient (subsystem R L) a (wallProduct a J)`. Here `wallProduct a J` is the Library's
  family \(S,\Lambda\mapsto\prod_{e\in J}[e\notin S]\,\Lambda(e|_a)\), written with the projected
  roots, and `coefficient` is the value at \(\Lambda=0\) of a family in the sense of Arthur's
  limit (3.8), taken along imaginary parameters off the walls. The factor
  \(2/\langle e,e\rangle\) turns \(\Lambda(e|_a)\) into \(\Lambda(\check e_{\tilde M})\).

`RhoFamilyStatement` is the conjunction of three statements.

1. *Product form.* For all `a`, `T`, `N`, `x`, `S` and `Λ`, `rhoChambers a T N x S Λ` is the
   product over `e ∈ T` of `1` if `e ∈ S` and of
   `rhoCorrection (N e) (x e) (I * Λ (restrictedCoroot a e))` otherwise. This is MW's
   \(\rho(\pi_\lambda:\Lambda,\tilde P')=\prod_{\check\alpha}\prod_{e\in E_{\check\alpha}(\pi)}c_e(\langle\Lambda,\check\alpha\rangle)\),
   with the product over \(\check\alpha\in\check\Sigma_{\star,P'|P}(\mathcal A_{\tilde M})\). It holds for every
   finite `T`, as an identity of the values that Lean assigns everywhere: Mathlib's `Gamma` is
   \(0\) at its poles and the inverse of \(0\) is \(0\). Read as an identity of meromorphic
   functions it applies where the factors are regular and the inverses exist. For instance
   `rhoCorrection N 0 0 = 0`, since \(\Gamma_0(0)\) is \(0\) in Lean, whereas for generic \(x\)
   the meromorphic \(c_e(0)\) is \(1\).
2. *The rank-one factors.* If `x` is not an integer, then `rhoCorrection N x 0 = 1` and the
   complex derivative of `rhoCorrection N x` at `0` is `(-1) ^ N * gammaOne x`. This is
   \(c_e(0)=1\) and \(c_e'(0)=\epsilon(e)\Gamma_1(x)\). The hypothesis keeps \(\pm x\) away from the
   nonpositive integers, the points where \(\Gamma_0\) has a pole or a zero. When
   \(\langle\lambda,\check\alpha\rangle\) is imaginary, \(x\) is imaginary, and the hypothesis says
   \(x\neq0\).
3. *Face values and the root-product expansion.* Assume `IsRootSet R` and `IsLeviSpace R a`, that every `e ∈ T`
   is in `R` with `restrictedRoot a e ≠ 0`, and that no `x e` with `e ∈ T` is an integer. Then
   `HasLimits R a (rhoChambers a T N x) (rhoLeviValue R a T N x)` holds. So for every Levi space
   `L` and every point `y` regular for `L`, the values \(c^Q_M\) of the family at the parabolic `Q`
   of `y` tend to `rhoLeviValue R a T N x L`, which is \(\rho^{\tilde L}_{\tilde M}(\pi_\lambda)\). In
   particular these limits depend only on `L`.
   Moreover `rhoLeviValue R a T N x a = 1` and
   \[
   \texttt{coefficient R a (rhoChambers a T N x)}=\sum_{J\subseteq T}\Big(\prod_{e\in J}i\,\frac{2}{\langle e,e\rangle}\,\epsilon(e)\Gamma_1(x_e)\Big)
   \,\texttt{coefficient R a (wallProduct a J)}.
   \]
   The factor \(i\,(2/\langle e,e\rangle)\) appears because the Library's root-product formula
   treats the factor of \(e\) as a function of the real variable \(t=\Lambda(e|_a)\), and
   \(t\mapsto c_e(i\,(2/\langle e,e\rangle)\,t)\) has derivative
   \(i\,(2/\langle e,e\rangle)\,c_e'(0)\) at \(0\).

## The expansion and MW's formula (4)

The third statement is the expansion that the Library's root-product formula
(`coefficient_rootProduct` of `OutsideRootFactors`) gives for the family `rhoChambers`. It is not
an identification with MW's printed formula (4), and the two disagree by a sign already in rank
one.

Take for `E` a real line, \(R=\{e,-e\}\) with \(e\neq0\) of any length, `a` the whole line,
\(T=\{e\}\), \(N=0\) (so \(\epsilon(e)=1\)), and a nonintegral \(x=x_e\). Write \(t=\Lambda(e)\). The
restricted coroot is \(\check e=2e/\|e\|^2\), of length \(m=2/\|e\|\), and
\(\Lambda(\check e)=2t/\|e\|^2\). The two chambers are \(S=\{e\}\), the chamber of \(\tilde P\), and
\(S=\{-e\}\). There the Library's denominators \(\theta\) are \(it/\|e\|\) and \(-it/\|e\|\), and
`rhoChambers` takes the values \(1\) and \(c_e(2it/\|e\|^2)\). So the value at \(0\) is the limit of
\[
\frac{\|e\|}{it}\bigl(1-c_e(2it/\|e\|^2)\bigr)\longrightarrow -\frac{2}{\|e\|}\,c_e'(0)=-m\,\Gamma_1(x).
\]
In the terms of the third statement, `coefficient R a (wallProduct a ∅) = 0` and
`coefficient R a (wallProduct a {e})` is the limit of \(t/(-it/\|e\|)\), that is \(i\|e\|\); the sum is
\(i\,(2/\|e\|^2)\,\Gamma_1(x)\cdot i\|e\|=-m\,\Gamma_1(x)\). At \(x=1/2\) the digamma recurrence gives
\(\Gamma_1(1/2)=\tfrac14(\psi(-1/4)-\psi(3/4))=1\), so the value is \(-m\). With the one positive
coroot, MW's printed (4) reads \(m\,\epsilon(e)\Gamma_1(x)=m\), where \(m\) is the volume of
\(\mathcal A^{\tilde G}_{\tilde M}/\mathbb Z\check e\).

For the split \(SL_2\) of the Library, \(e=2\), so \(m=1\), `rhoChambers` takes the value
\(c_e(i\Lambda(1))\) on the lower chamber as in MW's (2), and the value at \(0\) is
\(-\Gamma_1(x)\) (at \(x=1/2\): \(-1\), against \(+1\) for (4)). For \(\|e\|^2=2\) the root is its own
coroot and \(m=\|e\|=\sqrt2\).

If the factor of a chamber \(\tilde P'\) is read in the coordinate of the coroot positive for
\(\tilde P'\), then the factor of a root \(e\) negative for \(\tilde P'\) is \(z\mapsto c_e(-z)\), whose
derivative at \(0\) is \(-c_e'(0)\). In rank one the value \(-m\,c_e'(0)\) is then \(m\) times the
derivative of the factor of \(\{-e\}\) in that coordinate, which has the shape of (4) with
\(-c_e'(0)\) in place of \(c_e'(0)\). The module does not convert between these conventions and makes
no claim about (4) beyond this computation.

## Scope

The module does not evaluate `coefficient R a (wallProduct a J)` in general. MW's formula (4)
expresses \(\rho^{\tilde G}_{\tilde M}(\pi_\lambda)\) through the volumes \(m(\underline{\check\alpha})\),
which they take from lemma 7.1 of their reference [3]; the file does not contain that
evaluation. The file does not define the representations
\(\pi_\lambda\), the operators \(M(\pi_\lambda;\Lambda,\tilde P')\), the integers \(N_e\), or the parameters
\(\mu(e)\) and \(\lambda_0\): the roots, the integers and the numbers `x e` are arbitrary data. The file
also leaves out MW's identity
\(M^{\tilde G}_{\tilde M}=\sum_{\tilde L}\rho^{\tilde L}_{\tilde M}M^{rat,\tilde G}_{\tilde L}\) from corollary 6.5 of their
reference [2], their formula (3), the series expansion of \(\Gamma_1\), and their formula (5). It
states the three statements and does not prove them.
