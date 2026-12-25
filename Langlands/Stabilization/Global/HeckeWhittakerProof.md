# Proof of the global Whittaker multiplier and the twisted product formula

`heckeWhittaker` proves [HeckeWhittakerStatement](HeckeWhittaker.md). The
statement page gives the sources: Arthur, *The Endoscopic Classification of
Representations*, §3.2, for the passage from a common splitting to a common
Whittaker datum, and Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
§§5.3 and 7.3, for the virtual representation and the product formula. The
proof below only combines the two hypotheses of the statement, the twisted
product formula `Twisted.ProductStatement` and the product law
`HasArtinProduct` for root numbers of torus character lattices, with the
data of `HeckeWhittaker.Splitting`. It does not reprove either hypothesis.

Throughout, `HasFiniteProduct f z` means that \(f\) has finite multiplicative
support and \(\prod^{f}_v f(v) = z\). Three private lemmas record that this
property is preserved by pointwise products, quotients and inverses in
\(\mathbb C^\times\) (`finprod_mul_distrib`, `finprod_div_distrib`,
`finprod_inv_distrib`).

## The virtual root number

`Data.epsilon_product` proves the first conclusion. The tori `fixed` and
`target` of `HeckeWhittaker.Data` split over an algebraic closure (`pos`,
`neg`), and the additive character `ψ` is trivial on the field (`rational`).
So `HasArtinProduct ε` gives finite product one for
\(v \mapsto \varepsilon(X^*(T_{\mathrm{fixed}}), \psi)_v\) and for
\(v \mapsto \varepsilon(X^*(T_{\mathrm{target}}), \psi)_v\). Their pointwise
quotient is `d.epsilon ε`, with product \(1/1 = 1\).

## The splitting-normalized family at the reference

Fix the references \(a, b\), the relative data \(r\), the three compatibility
hypotheses, a convention \(n\) and `S : Splitting L a n Δ`. Applying
`Twisted.ProductStatement` to \(L, a, b, r\) gives, among its conclusions,

$$
 \prod_v I_v(a) = \prod_v II_v(a) = \prod_v IV_v(a) = 1
$$

(each with finitely many nontrivial factors), and, for the convention \(n\)
and the absolute family `S.absolute`, the independence clause
\(\Delta_{\mathbb A,n}(x;a) = \Delta_{\mathbb A,n}(x;b)\) at every match
\(x\) whose relative terms against \(a\) have finite support. The relative
data \(r\) is used only to apply `Twisted.ProductStatement` with \(a\) as
the first reference.

`Splitting.third_product` computes the absolute third term. The
compatibility `S.compatible` of the localization of the lift `S.lift`,
applied to the adelic cycle `S.lift.z` and the cycle `a.obs.k`, gives finite
product of the local pairings equal to the global pairing of the projected
cycle with `a.obs.k`. The projection is `a.obs.z` by `S.lift.projects`, and
the local pairings are the values `S.third v` by `S.lift.components`. Hence
\(\prod_v c_v = B(a)\), the value `a.obs.value`.

`Splitting.base_product` computes the product of \(\Delta_v(a)\). By
`S.base` each \(\Delta_v(a)\) is `baseValue`, which unfolds, according to
the convention, to

$$
 (I_v(a)\,c_v)^{-1}\,II_v(a)\,IV_v(a)
 \quad\text{or}\quad
 I_v(a)\,II_v(a)^{-1}\,c_v\,IV_v(a).
$$

Combining the four product formulas gives the product \(B(a)^{-1}\) in the
prime convention and \(B(a)\) in the renormalized convention; in both cases
this is `a.weight L n`.

## Products at an arbitrary match

`absolute_product` shows that if \(\Delta\) is absolute for \(n\) and
\(\prod_v \Delta_v(a) = w(a)\), then for every match \(x\) with finitely
supported relative terms \(\rho_v = \)`L.ratio n x a.x v`,

$$
 \Delta_v(x) = \rho_v\,\Delta_v(a),\qquad
 \prod_v \Delta_v(x) = \Big(\prod_v \rho_v\Big)\,w(a)
   = \Delta_{\mathbb A,n}(x;a),
$$

the first identity being the absolute property and the last the definition
of `Twisted.deltaA`.

## Assembly

In `heckeWhittaker`, put \(\Delta_{\psi,v}(x) = \varepsilon_v\,\Delta_v(x)\).

- The family \(\Delta_\psi\) is absolute for \(n\): the factor
  \(\varepsilon_v\) cancels in \(\Delta_{\psi,v}(x)/\Delta_{\psi,v}(y)\)
  (`mul_div_mul_left_eq_div`), leaving the ratio of `S.absolute`.
- \(\prod_v \Delta_{\psi,v}(a) = 1\cdot w(a)\) by `Data.epsilon_product`
  and `Splitting.base_product`.
- At a match \(x\) with finitely supported relative terms against \(a\),
  the independence of the reference is the clause of
  `Twisted.ProductStatement` quoted above, the product of \(\Delta_v(x)\) is
  `absolute_product`, and the product of \(\Delta_{\psi,v}(x)\) is that
  product multiplied by the finite product one of \(\varepsilon_v\).
