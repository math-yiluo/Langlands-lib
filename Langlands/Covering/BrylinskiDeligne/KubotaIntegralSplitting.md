# Kubota's splitting of his cover over the integral points of SL₂

This module proves that Kubota's cover `KubotaCover s` of \(\mathrm{SL}_2(F)\) (module
`Langlands.Covering.BrylinskiDeligne.KubotaCover`) splits over the integral points
\(\mathrm{SL}_2(\mathcal O)\) of a valuation ring, when the Steinberg symbol \(s\) is trivial on
pairs of units and on principal units in its first argument. This is the situation of a
nonarchimedean local field whose residue characteristic does not divide the order \(m\) of the
Hilbert symbol.

## Setting and source

\(F\) is any field, `val : Valuation F Γ₀` a valuation with values in a linearly ordered
commutative group with zero, \(\mathcal O=\{y : \mathrm{val}(y)\le1\}\), and \(s\) a
`SteinbergSymbol F A` with values in a commutative group \(A\). Kubota's factor set is
\(a(\sigma,\tau)=(x(\sigma),x(\tau))\,(-x(\sigma)^{-1}x(\tau),x(\sigma\tau))\), where \(x(\sigma)\) is
the lower-left entry \(\gamma\) of \(\sigma\) when \(\gamma\ne0\) and the lower-right entry
\(\delta\) otherwise (T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), formula (2), source ID `kubota-1967-topological-covering-sl2`). In the Library this
is `kubotaFactor s` with \(x(\sigma)\) given by `sl2BruhatUnit`.

The correction function is the classical function \(\kappa\) of Kubota for the places prime to
\(m\):
\[
\kappa(\sigma)=\begin{cases}(\gamma,\delta) & 0<|\gamma|<1,\ \delta\neq0,\\ 1 & \text{otherwise.}\end{cases}
\]
The 1967 paper cited above does not treat this splitting, and the module relies on no source for
it: the relation \(\kappa(\sigma\tau)=\kappa(\sigma)\kappa(\tau)a(\sigma,\tau)\) on integral
matrices is proved directly below.

## Declarations

- `sl2UpperUnipotent t` (\(x(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}\)) and `sl2WeylElement F`
  (\(w_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}\)), with the entry formulas for \(x(t)g\) and
  \(w_0g\), \(w_0^4=1\) (`sl2WeylElement_pow_four`) and the Bruhat factorization
  `sl2_eq_of_ne_zero`: for \(\gamma\neq0\),
  \(g=x(\alpha/\gamma)\,x(-\gamma^{-1})\,(w_0\,x(-\gamma)\,w_0^3)\,x(-\gamma^{-1})\,x(\delta/\gamma)\).
- `kubotaIntegralCorrection val s` is \(\kappa\); `kubotaIntegralCorrection_congr` shows it depends
  only on the lower row.
- `kubotaIntegralCorrection_upper_mul`: \(\kappa(x(t)g)=\kappa(x(t))\kappa(g)a(x(t),g)\) for all
  \(t\) and \(g\) (left multiplication by \(x(t)\) does not change the lower row).
- `kubotaIntegralCorrection_weyl_mul`: \(\kappa(w_0g)=\kappa(w_0)\kappa(g)a(w_0,g)\) for integral
  \(g\). The proof distinguishes cases on the lower-left entry \(\gamma\) of \(g\): \(\gamma=0\),
  \(0<|\gamma|<1\), and \(|\gamma|=1\); in the last case it distinguishes further on the upper-left
  entry \(\alpha\): \(\alpha=0\), \(0<|\alpha|<1\), and \(|\alpha|=1\). It uses that \(s\) is
  trivial on pairs of units (`hU`) and on principal units in its first argument (`hP`), together
  with \(s(1,b)=1\) and \(s(-b,b)=1\).
- `kubotaIntegralGood val s` is the submonoid of integral \(g\) with
  \(\kappa(gh)=\kappa(g)\kappa(h)a(g,h)\) for every integral \(h\); it is closed under products by
  the factor set relation `kubotaFactor_cocycle`.
- `mem_kubotaIntegralGood`: every integral matrix is in it. If \(|\gamma|=1\), the factorization
  `sl2_eq_of_ne_zero` has integral factors, each of them good. If \(|\gamma|<1\), then
  \(|\alpha\delta|=|1+\beta\gamma|=1\), so \(|\alpha|=1\) and \(w_0g\) has lower-left entry of
  valuation one; then \(g=w_0^3(w_0g)\).
- `kubotaIntegralCorrection_mul` is the resulting relation, and **`kubotaIntegralSplitting val s hO
  hU hP`** is the homomorphism \(g\mapsto(\kappa(g),g)\) from `integralSpecialLinear 2 O` to
  `KubotaCover s`, for any subring \(O\) with \(y\in O\iff\mathrm{val}(y)\le1\) (`hO`);
  `kubotaIntegralSplitting_right` and `kubotaIntegralSplitting_left` give its components.
