# Relative transfer factors and a prescribed base value

The formulas are from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.1 p. 28 and I.2.2 pp. 29–33
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The input index $D$ stands for the set of matching pairs. We isolate the
calculation with supplied root and cohomological data.

## Root contribution

For a Galois orbit of indivisible restricted roots, `RootTerm` records a
finite extension $K/F$, a type flag, the complex dual norm value
$u=(N\widehat\alpha)(s)$, the norm value $z=(N\alpha)(\nu)$ in $K^\times$,
the $a$-datum and the character $\chi$ of $K^\times$. In the order of
I.2.2, cases (a)–(d), `rootArgument` is

| Type and dual norm | Argument |
| --- | --- |
| type 1, $u\ne1$ | $(z-1)/a$ |
| type 2, $u\ne\pm1$ | $(z^2-1)/a$ |
| type 2, $u=-1$ | $z+1$ |
| either type, $u=1$ | $1$ |

Nonvanishing is required so that the character can be evaluated.
`RootProduct.deltaII` multiplies the resulting character values over the
supplied finite orbit index. In the last case the contribution is one.

## Cohomological contribution

For each ordered pair $x,y\in D$, `PairingTerm` takes two
[two-term complexes and a pairing](../Principal/TorusComplex.md).
The acting groups are the Galois group of the chosen algebraic closure
and the [local Weil group](../../Weil/Local/Assembly.md) built from that
closure. The complexes specify their own regularity conditions on
cochains. The two inputs to the pairing are cycles in the conventions
of `TorusComplex.IsCycle`. For the complexes of I.2.2 these are to
represent $(V,\nu_1)$ and $(\widehat V_1,s)$. `deltaImp` takes the inverse
of the pairing, combining the contributions of $\Delta_I$ and
$\Delta_{III}$. The relative factor is

$$
 B(x,y)=\Delta_{II}(x)\Delta_{II}(y)^{-1}\Delta_{\rm imp}(x,y).
$$

There is no $\Delta_{IV}$ term. The orbital forms account for the
discriminants.

## Normalization

`BifactorNormalizationStatement` is an algebraic criterion for the
relative factor above. Given $x_0\in D$ and $c\in\mathbb C^\times$, a
unique $\Delta$ with $\Delta(x_0)=c$ and
$\Delta(x)\Delta(y)^{-1}=B(x,y)$ exists if and only if
$\Delta_{\rm imp}(x,y)\Delta_{\rm imp}(y,z)=\Delta_{\rm imp}(x,z)$ for
all triples. Indeed, the root terms cancel at the middle point and the
only possible value is $\Delta(x)=B(x,x_0)c$.

This file states the criterion without proving it. It does not construct
the orbit index, $a$-data, $\chi$-data, dual complexes, pairing or cycles
from an endoscopic datum, or assert the transitivity of arbitrary such
inputs. Verifying those identifications is essential when using the
formula for a specific datum.
