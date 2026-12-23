# From induction of integrals to induction of germs

`GermInductionLaws` states the common step in Mœglin–Waldspurger, vol. 1,
II.2.11–13 (pp. 274–276). With the notation of `GermLeviInterval`, let $m$
index $M$ and $F$ describe the allowed distributions $\gamma$ near the
prescribed class of $R$. In the application, their inductions $\gamma^M$
have $G$-equisingular support. The assertion is
$$
 g^G_M(\gamma^M) = \sum_{k} c^G_R(M,k)\,(g^k_R(\gamma))^G
$$
eventually along $F$, as equality of distributions. The ordinary and
endoscopic integrals use $c=d$. The stable version uses $c=e$ and takes the
product of fixed centers in the complementary case as an input.

The test quotients `T`, constant terms `s`, weighted maps `J` and germ
representatives `g` are indexed on the interval. The following are explicit
premises.

* `J` is the identity at the two ambient endpoints $G,G$ and vanishes for
  indices outside the required order. Extend the germ family by zero for
  such indices when applying the formula.
* Induction of the integral holds on $\gamma$ and on the relevant lower
  germ values. These are the uses of II.1.7, II.1.15(1) or II.1.14(ii),
  according to the version.
* The expansion for $M$ in $G$ and those for $R$ in each contributing Levi
  hold eventually for each test. The neighborhoods can depend on the test.
* The asserted induction of germs holds in proper Levi spaces, the
  induction hypothesis used after II.2.11(2).
* Both top terms belong to `geometricAt` for the local filter `N`, with
  finite-dimensional local test quotient. This allows comparison on one
  neighborhood for all tests.

The common step assumes the support, proximity and integral identities in
these forms. It does not construct the underlying orbital integrals or
establish equisingularity of their supports.
