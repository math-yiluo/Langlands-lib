# A single-place adelic cocycle

Let $E/F$ be a finite Galois splitting field for a torus $T$, inside
the given algebraic closure. For a cocharacter $x$ over $E$,
`GivesValue` requires that the reduction of an adelic cocycle have
the value $\kappa(x)$ in `HasAdelicTorusValue` for **every** fixed
dual element $\kappa$. The evaluation uses extension of $x$ to the
geometric cocharacter lattice.

Suppose that $x$ has norm zero under the local subgroup. The proof of
`witness` applies `adelicLift_cocycle` and `adelicLift_value` to the
idèle cochain and the comparison in `CompatibleLift`. Restriction of
the absolute group to the finite splitting field is locally constant,
as needed for the lifted cocycle.

* At a finite place `finite_single` takes a normalized local fundamental
  cocycle $z$. The local projection of the resulting adelic cocycle is
  `finiteFormula`. For the restriction $k$ of the local Galois element
  to the completed extension and the decomposition map $d$, this is
  the product over $l$ of the cocharacters $d(kl)x$ evaluated on
  $z(k,l)$ in the local closure. `finite_restrict` identifies $d(k)$
  with the restriction of the global decomposition map.
* At a real place `real_single` assumes `RealFundamentalClassStatement`
  and a complex place of $E$ above the real place. Use the sign idèle
  at the pair of conjugations. The identity row gives one. In the
  conjugation row only the factor with $l$ equal to conjugation can
  contribute. Since $kl=1$, the product is $x(-1)$.

The support assertions in both theorems use `AdelicTorusPlaces` to
show that all translates project trivially at the other places, and
that at the chosen place every translate outside the decomposition
group projects trivially. The conclusions concern a specified
norm-zero cocharacter. Identifying these formulas with a given local
cohomology class is a separate step.
