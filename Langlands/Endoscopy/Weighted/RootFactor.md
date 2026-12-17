# Restricted root factors and the type 3 correction

For one Galois orbit of indivisible restricted roots, let $E$ be its root field,
$a\in E^\times$ its $a$-datum and $\chi$ its character, extended by zero.
Write $\nu$ for the value of the norm of the root on the torus element.
`restrictedRootCase` uses the type and the dual norm value $s$ as in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.2, pp. 32–33. `RootFactor.mw` evaluates the character on the following
arguments.

| Case | Condition | Argument |
|---|---|---|
| ordinary (a) | type 1, $s\ne1$ | $(\nu-1)/a$ |
| squared (b) | type 2, $s\ne\pm1$ | $(\nu^2-1)/a$ |
| doubled (c) | type 2, $s=-1$ | $\nu+1$ |
| omitted (d) | $s=1$ | $1$ |

Case (c) is indexed here by the indivisible root whose double is of type 3.
`RootFactor.corrected` uses $(\nu+1)/2$ there, following Waldspurger,
*Errata* (3 November 2009), §2, pp. 1–2. In characteristic zero the two
expressions are nonzero exactly under `RootFactor.Regular`, by factoring the
difference of squares. Invalid inputs to the zero extension have no role as
matching regular pairs.

`correctedDeltaII_eq` divides the original product by the product $S$ of
$\chi(2)$ over case (c). On a symmetric orbit, the automorphism sending the
root to its negative inverts the character and fixes $2$, so $\chi(2)^2=1$.
Trivial asymmetric characters satisfy the same identity with the identity
automorphism. `typeThreeCorrection_sq` multiplies these identities.

Kottwitz–Shelstad, [*On splitting invariants and sign conventions in endoscopic
transfer*](https://arxiv.org/abs/1201.5658v1), (1.0.1)–(1.0.4) and Proposition
3.5.2, describe the alternative of multiplying the splitting term by the
product of quadratic signs. For the symmetric quadratic restriction and
trivial asymmetric choice this is $S$. `deltaPrime_move_correction` and
`deltaD_move_correction` prove the multiplication identities for this change
in both conventions, omitting the discriminant. Each uses a single torus.
They leave the identification of the cohomological splitting invariant with
its formula separate.

For the unramified choices on p. 164 of Mœglin–Waldspurger I.6.3, each
character on nonzero arguments is trivial or $(-1)^{v(z)}$ and $v(a)=0$.
`deltaII_adapted` uses $v(2)=0$ and even valuations of the nonzero terms
$\nu\pm1$ as in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§2.7 (3), p. 126. Multiplicativity reduces the squared case to those two
terms. Both products and $S$ are then one. The lemma only needs the indicated
values of the integer functions $v$, which may be assigned arbitrary values
at zero. It proves the arithmetic step once the root fields, unramified
choices, regularity and valuation conditions have been supplied. The
implicit factor of I.2.2 requires its own pairing calculation.
