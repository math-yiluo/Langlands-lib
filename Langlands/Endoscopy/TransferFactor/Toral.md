# Galois actions on roots, `a`-data, `χ`-data, `Δ_II` and `Δ_IV`

This module sets up the part of Langlands–Shelstad, *On the definition of
transfer factors* (Math. Ann. 278, 1987), that depends only on the character
lattice of a maximal torus with its Galois action and its set of roots:
`a`-data (§2.2), `χ`-data (§2.5), and the two factors that are built from them
and from the point $\gamma$ alone, $\Delta_{II}$ (§3.3) and $\Delta_{IV}$
(§3.6). The Galois setting is that of the Library's character lattices: for a
field extension $K/F$ the Galois group is $\Gamma = $ `K ≃ₐ[F] K`, and a lattice
is an additive group `X` with a representation
`ρ : Representation ℤ (K ≃ₐ[F] K) X`. For a torus $T$ over $F$ split by $K$
one takes $X = X^*(T)$, and for a maximal torus of a reductive group the set
`R : Finset X` of its roots.

## Root sets and orbits

- `IsGaloisRootSet ρ R`: `R` is stable under $\Gamma$ and under
  $\alpha\mapsto-\alpha$, and $0\notin R$. No reducedness is assumed.
- `orbitSetoid ρ`: $\alpha\sim\beta$ iff $\alpha=\sigma\beta$ for some
  $\sigma\in\Gamma$; `orbits ρ S` is the finite set of $\Gamma$-orbits meeting
  `S`.
- `IsSymmetric ρ α`: the orbit of $\alpha$ contains $-\alpha$ (LS §2.1, "symmetric";
  otherwise asymmetric).
- `rootFieldUnits ρ α` is the group of units of $K$ fixed by
  $\Gamma_{+\alpha}=\{\sigma:\sigma\alpha=\alpha\}$, and `pmRootFieldUnits ρ α`
  the group fixed by $\Gamma_{\pm\alpha}=\{\sigma:\sigma\alpha=\pm\alpha\}$. When
  $K/F$ is Galois (finite, or a separable closure acting on $X$ through a finite
  quotient), these are $F_{+\alpha}^\times$ and $F_{\pm\alpha}^\times$ of LS §2.5,
  the fixed fields of $\Gamma_{+\alpha}$ and $\Gamma_{\pm\alpha}$.
- `IsRootNorm ρ α x`: $x=y\,\tau(y)$ with $y\in F_{+\alpha}^\times$ and
  $\tau\in\Gamma$ with $\tau\alpha=-\alpha$. For symmetric $\alpha$ such a
  $\tau$ restricts to the nontrivial automorphism of the quadratic extension
  $F_{+\alpha}/F_{\pm\alpha}$, so this says that $x$ is a norm from
  $F_{+\alpha}^\times$.

## `a`-data and `χ`-data

`IsADatum ρ R a`, for `a : X → Kˣ`, is LS §2.2: (i) $a_{\sigma\alpha}=\sigma(a_\alpha)$
for $\sigma\in\Gamma$, $\alpha\in R$; (ii) $a_{-\alpha}=-a_\alpha$.

`IsChiDatum ρ R χ`, for `χ : X → Kˣ → ℂˣ`, is LS §2.5 for a local field:
(i) $\chi_\alpha$ is a character of $F_{+\alpha}^\times$ (encoded as
multiplicativity on `rootFieldUnits ρ α`; the values of `χ α` off
$F_{+\alpha}^\times$ play no role);
(ii) $\chi_{-\alpha}=\chi_\alpha^{-1}$ and $\chi_{\sigma\alpha}=\chi_\alpha\circ\sigma^{-1}$,
the latter written as $\chi_{\sigma\alpha}(\sigma x)=\chi_\alpha(x)$ for
$x\in F_{+\alpha}^\times$;
(iii) if $[F_{+\alpha}:F_{\pm\alpha}]=2$, that is if $\alpha$ is symmetric,
$\chi_\alpha$ restricted to $F_{\pm\alpha}^\times$ is the quadratic character
attached to $F_{+\alpha}/F_{\pm\alpha}$. For a local field this is the
character with kernel the norm group, which has index $2$ by local class field
theory; the definition writes it as the value $1$ on norms (`IsRootNorm`) and
$-1$ elsewhere.
LS require the characters to be continuous; `IsContinuousChiDatum` adds
continuity on $F_{+\alpha}^\times$ for a topology on $K$. The `χ`-data of LS are
those satisfying both `IsChiDatum` and `IsContinuousChiDatum`; the factors of
this module use only `IsChiDatum`.

## Points and the two factors

`IsRationalPoint ρ γ`, for `γ : Multiplicative X →* Kˣ`, says
$\gamma(\sigma\chi)=\sigma(\gamma(\chi))$: a point of $T(K)$ fixed by
$\Gamma$, that is a point of $T(F)$ when $K/F$ is Galois. `rootValue γ α` is
$\alpha(\gamma)$, and `rootArgument a γ α` is $(\alpha(\gamma)-1)/a_\alpha$.

`deltaII ρ R RH a χ γ` is LS (3.3),
$$
\Delta_{II}(\gamma_H,\gamma_G)=\prod_\alpha\chi_\alpha\Big(\frac{\alpha(\gamma)-1}{a_\alpha}\Big),
$$
the product over representatives $\alpha$ of the $\Gamma$-orbits of roots of
$T$ outside $H$. Here `R` is the set of roots of $T$ in $G^*$, `RH` the subset
of roots coming from $H$ through the admissible embedding $T_H\to T$, and
$\gamma$ the image of $\gamma_H$. The representative of each orbit is the one
given by `Quotient.out`. `chiValue` evaluates a function on $K^\times$ at an
element of $K$, with value $0$ at $0$; for strongly regular $\gamma$ every
$\alpha(\gamma)\ne1$, so this value is never used.

`weylDiscriminant v R γ` is
$D_{G^*}(\gamma)=\big|\prod_{\alpha\in R}(\alpha(\gamma)-1)\big|^{1/2}$ of LS
(3.6) for an absolute value `v` of $F$; LS use the normalized absolute value of
$F$, which is the value to pass. The product is fixed by $\Gamma$, hence lies in
$F$ when $K/F$ is Galois; `descend` returns the element of $F$ with that image
(and $0$ if there is none). `deltaIV v R RH γ` is LS's definition
$\Delta_{IV}(\gamma_H,\gamma_G)=D_{G^*}(\gamma)\,D_H(\gamma_H)^{-1}$, where the
roots of $T_H$ in $H$ are transported to `RH`, so that
$D_H(\gamma_H)$ is the same expression over `RH`.

## Results proved

- `rootArgument_galois`: for `a`-data and a rational point,
  $(\sigma\alpha(\gamma)-1)/a_{\sigma\alpha}=\sigma\big((\alpha(\gamma)-1)/a_\alpha\big)$.
- `chiValue_rootArgument_galois`: for `a`-data, `χ`-data and a rational point,
  $\chi_{\sigma\alpha}\big((\sigma\alpha(\gamma)-1)/a_{\sigma\alpha}\big)=
  \chi_\alpha\big((\alpha(\gamma)-1)/a_\alpha\big)$. This is the computation
  displayed by LS right after (3.3). The proof notes that the argument is fixed
  by $\Gamma_{+\alpha}$ (by the previous result), so lies in $F_{+\alpha}^\times$
  when nonzero, and applies condition (ii) of `χ`-data.
- `deltaII_eq_prod_of_representatives`: `deltaII` equals the product computed
  with any choice of a root in each orbit, so it does not depend on the choice
  of representatives (LS, remark after (3.3)). The proof compares each
  representative with `Quotient.out` through an element of $\Gamma$ and applies
  the previous result.
