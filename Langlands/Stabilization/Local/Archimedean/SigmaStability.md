# Detecting stable multiplier tensors

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.3, printed pp. 1106–1107, (4)–(5) and the argument for IX.6.4.
This is the step that rules out unstable coefficients in the proper
Levi case. It uses the separation proposition IX.5.15, pp. 1085–1091.

Let $D$ be a distribution space with the dual measure line, $D_0$ its
stable subspace, and $\beta_j$ a basis of $D/D_0$. These can model the
elliptic spaces first and the tempered spaces in the last paragraph of
IX.7.3. Apply the criterion to a tensor $\sigma$ such as the value of the
IX.6.3 coefficient at a stable distribution. Write
\[
 (1\otimes q)\sigma=\sum_{j\in s}u_j\otimes\beta_j,\qquad
 q:D\longrightarrow D/D_0.
\]
Working modulo $D_0$ implements the omission of the stable terms when
testing against $f$ with zero stable image. The input `I j f z` models
$I^{\tilde M}(\tilde\pi_j,z,f_{\tilde M})$ for a representative of
$\beta_j$. The intended sets `types Ω` consist of these unstable tests
of compact types in $\Omega$.

`GammaPresentation` supplies the finite shifted $\Gamma_1$ expansions of
the multipliers on the imaginary axis, parametrized in `E` and embedded
in the complex space `V` by `axis`. It includes positive relative rank,
a common orientation, imaginary shifts and `GammaCoordinates` for each
term relative to finite lists of permitted arguments and exceptional
equations. The intended exceptional equations cut out hyperplanes invariant
under the ambient central translations.

`SigmaStabilityStatement` assumes `GammaOneSeparationStatement`, entire
test evaluations and the following two conditions.

* `Interpolates` gives, for any finite set $s$, a finite $\Omega$ and
  exceptional hyperplanes outside which every coordinate vector on $s$
  occurs as $(I(j,f,z))_{j\in s}$ for some $f$ of these types. This is
  the complex-parameter input used in IX.7.3 (5). The printed statement
  of IX.5.6 ter, p. 1073, quantifies over imaginary parameters. The
  extension to complex parameters is an explicit hypothesis here.
* `FinitePoles` is IX.7.3 (4) for the projected tensor. For each $\Omega$
  one finite list of hyperplanes works for all $f$ of these types.
  Off this list, $\sum_{j\in s}I(j,f,z)u_j(z)$ agrees locally on the
  common regular locus of the expansions with a holomorphic germ.
  This formulation permits cancellations of poles.

The conclusion is $\sigma\in\operatorname{im}(U\otimes D_0\to U\otimes D)$.
The criterion isolates the implication from the polar and interpolation
conditions. Obtaining the polar condition from the two theta identities
is a separate step of IX.7.3.
