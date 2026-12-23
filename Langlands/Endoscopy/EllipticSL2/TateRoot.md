# The quadratic Tate character and the root factor

Fix $E=F(\sqrt d)$, a quadratic field extension in characteristic zero, and a
separable closure $K$. Write $S$ for the norm-one torus. This computation
uses the model of `LiftClass` for the comparison in Kaletha, *Covers of
reductive groups and functoriality*, (4.3.3)–(4.3.4) and the proof of
Proposition 4.5.1. The splitting term uses Langlands and Shelstad, *On the
definition of transfer factors*, §2.3.

Assume `LocalClasses d`. The homomorphism `tateCharacter` on $H^1(F,S)$
uses the inverse norm boundary followed by the isomorphism from the norm
quotient to the signs and inclusion into $\mathbb C^\times$. Its value on
$\partial(a)$ is the norm sign of $a$. Writing both classes as boundaries
shows that its value on $x/y$ is $1$ if $x=y$ and $-1$ otherwise.

For an embedding $E\to K$ the following results identify the character
with the pairing against `quadraticKappa` on **every** class.

* Over nonarchimedean local fields, `tateCharacter_pairing` applies
  `quadraticKappa_pairing_div` with denominator the identity.
* For $F=\mathbb R$ and $K=\mathbb C$, `tateCharacter_real_pairing` writes
  the class as a boundary and uses `hasRealNormValue_iff_sign` and the
  positivity criterion in `localStatement`.

`tateRoot` evaluates the character at `pinnedClass` on a matched lift and is
zero elsewhere. Replacing the pinned class by the quotient in `RootBoundary`
and applying `classSign_lift` identifies it with `pinnedRoot`, giving the
genuine function `tateRootFunction`. In particular `pinnedClass_real_pairing`
identifies the real cocharacter pairing on this class with the pinned sign.

On the auxiliary pullback a pair $(y,p)$ consists of an extension unit and
a root lift with the same projection to $S(F)$. For a character $\rho$ on
$E^\times$, the comparison multiplier is the Tate character of `liftClass`
times $\rho(y)$. On a match, `pinnedClass_mul_liftClass` cancels the two
copies of the scalar class $\partial(u)$ by exhibiting $u^2$ as the norm
of the scalar $u$. Only $\partial(-\delta_{01}t)$ remains for pinning scale
$t$. Thus `tateRoot_auxiliary_entry` gives the norm sign of
$-\delta_{01}t$ times $\rho(y)$.
