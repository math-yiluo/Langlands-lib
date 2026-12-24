# Character changes and normalized induction

Mœglin–Waldspurger IV.1.6, p. 438, first changes the twisting character
by multiplying a representation by a character in a left chart. The
imaginary twists of IV.1.2, p. 429, use the same operation. The statement
`InductionMultiplierStatement` describes the ordinary induced spaces in
these changes. It is derived from the normalized right covariance of the
sections in `InductionSections`.

Let $p$ be a lift with inducing representation $\sigma$ on the full
Levi of $P$. Let $C$ be a multiplier whose factor has norm one everywhere
on the twisted space. Its ordinary character $\chi$ is then unitary.
`Multiplier.IsShift` specifies an imaginary exponent $\mu$ such that
$\chi(\exp Y)=\exp(\mu Y)$ on the split component of $P$. The statement
asserts existence of a shift and gives the following conclusions for every
such shift and every complex exponent $\nu$.

* Pass from $(\sigma,\nu)$ to $(\chi|_M\sigma,\nu+\mu)$. If $\sigma$
  has split exponent $\nu$, the new representation has split exponent
  $\nu+\mu$.
* There is a unique linear isometric equivalence $V$ of the induced
  Hilbert spaces satisfying `NormalizerLift.IsModification`. It takes
  the embedded section $F$ to the section $x\mapsto\chi(x^{-1})F(x)$
  and maps the continuous sections onto the new continuous sections.
  Thus for the ordinary actions $\pi,\pi'$ one has
  $\pi'(g)V=\chi(g)V\pi(g)$.
* The test `FullCommutant` is equivalent for the two inductions.
  The Weyl stabilizer is unchanged since the character extends to the
  ambient group. Conjugation by $V$ identifies the commutants.

No triviality of $\chi$ on the maximal compact is assumed. In particular
the inducing representation on the zero Levi can change. This statement
concerns ordinary induction and does not assert a comparison of normalized
Knapp–Stein operators.
