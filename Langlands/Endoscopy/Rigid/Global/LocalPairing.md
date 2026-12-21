# Evaluating the augmentation characters of the local band

`Langlands.Endoscopy.Rigid.Global.evalU` makes explicit the pairing needed
for [localization of bands](BandLocalization.md). The groups and conventions
come from two papers of T. Kaletha.

* *Rigid inner forms of real and p-adic groups*,
  `kaletha-rigid-inner-forms-2016`, PDF SHA-256
  `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`,
  §3.1 p. 570 (3.1)–(3.2), gives the finite quotients and transition.
* *Global rigid inner forms and multiplicities of discrete automorphic
  representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
  `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
  §3.3 pp. 30–31 around (3.11), uses the augmentation characters
  with values in $\frac1n\mathbb Z/\mathbb Z$ and inflation by pullback.

For a [local level](../Gerbe.md) with order $n>0$ and finite Galois
quotient $D$, let $f\in\mu_n(L)^D$ and let $\chi$ be an
[augmentation character](Characters.md). Choose $a_\tau\in\mathbb N$ with
$a_\tau/n=\chi(\tau)$ in $\mathbb Q/\mathbb Z$. Then `evalR` gives

$$
  \prod_{\tau\in D} f(\tau)^{a_\tau}.
$$

`Numerator.num` uses the torsion description of the additive circle.
`Numerator.pow_eq` shows independence of the representatives by writing
the difference of the exponents as an integral multiple of $n$. The sum
of the $a_\tau/n$ is zero modulo $\mathbb Z$, so the displayed product
is one on diagonal elements. This gives `evalU` on the quotient `LevelU`.
The formula on representatives proves additivity in the character by
adding exponents. Each character already gives a group homomorphism in
the point variable.

For $n\mid m$, the transition on representatives multiplies over each
fibre of the quotient map and raises to $m/n$. Regrouping the product
by these fibres gives `evalU_transition`, since $(m/n)a_\tau$ at
denominator $m$ represents the same fraction. Finally `evalU_smul`
reindexes the product by $\tau\mapsto\sigma^{-1}\tau$. Evaluation on
$\sigma x$ gives $\sigma$ applied to the evaluation on $x$ of the
character $\tau\mapsto\chi(\sigma\tau)$.
