# Extending elliptic distribution characters from a section

Fix a height with split coordinates, a Haar measure, and a section of the
elliptic lifts of trivial split character modulo conjugacy and phase. Assume
ordinary parabolic change for discrete series and the real group, twist and
unitary character hypotheses of `EllipticCharacterExtensionStatement`.

`EllipticSection.HasRows` requires a family of distribution characters $D_i$
for each representative, realized by a single elliptic inducing model at all
complex twists. Such choices exist. Given any one choice, there is a unique
family $F$ on all elliptic lifts satisfying `EllipticSection.ExtendsRows`.
Each $F_p$ is again realized by one model of $p$. Whenever $p$ is conjugate
to the representative at $i$ multiplied by a phase $a$ and twisted by an
imaginary parameter $t$, the required formula is
$$F_p(z)(f)=a D_i(t+z)(f)$$
for all complex parameters $z$ and smooth compactly supported tests $f$.
Uniqueness concerns the distributions after the rows are fixed. It places no
uniqueness requirement on the inducing models.

This derives the compatibility needed in Mœglin–Waldspurger IV.1.2–4,
pp. 429–433, from the separation of parameters and the induction formula of
Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41. The
ordinary return map in the model of $p$ can absorb the scalar from comparing
conjugate realizations. Thus a choice on the section suffices for the exact
phase and translation laws. Growth bounds on the rows are a separate issue.
