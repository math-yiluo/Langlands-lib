# Positive representatives under localization and endoscopic change

`PrenormParameters.parameterChanges` proves `ParameterChangesStatement`
for every `Comparison` between the geometric and descent parameters.
The coordinate maps are supplied by the `Change` data. The proof uses
normalization as in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.1.1 (1)–(4), pp. 749–750, for the maps of
VII.1.4, p. 757, and VII.1.7 (1), pp. 763–765.

## Restriction to a place

Write $C$ for the comparison and $x=r.\mathrm{onPair}(C.\mathrm{pair}(p))$
for the restriction of the pair underlying a positive parameter $p$.
Its torus coordinate is $r_T(\mu_p)$ by `Comparison.mu`. The lemma
`pair_omega` lifts `Comparison.omega` to equality in the Weyl subgroup.
Since the shift of a restriction is trivial, the cocycle of $x$ at
$\sigma$ is $r_W(\omega_p(r_\Gamma(\sigma)))$.

For any choice $H$ of local chambers, `H.normalize x` keeps the torus
coordinate and is normalized. By `Chambers.correct_mem` its cocycle lies
in the specified pointwise left cosets. `Chambers.normalize_classOf` uses
the identity conjugator to preserve the class of $x$, which `Comparison.phi_mk`
identifies with the restricted class. For any other normalized pair with
these coordinates and cosets, substitution of the torus equality puts
the correction in the subgroup at $x.\mathrm{mu}$. Thus
`Chambers.Normalized.eq_normalize` gives equality of the pairs.

## Endoscopic image

Pull $f.\mathrm{onPair}(C.\mathrm{pair}(p))$ back through the target
comparison $C'$ to a raw pair $x$. The Galois map of $f$ is the identity,
so the two comparisons give

$$
  \mu_x=f_T(\mu_p),\qquad
  \omega_x(\sigma)=f_W(\omega_p(\sigma))\,c_f(\sigma),
$$

where $c_f$ is the shift. For a positive $q$, `endoscopic_iff` identifies
`EndoscopicImage f p q` with `x.SameCosets q.val`. Indeed, both require
$\mu_q=\mu_x$ and test $\omega_q(\sigma)\omega_x(\sigma)^{-1}$ in
`localWeyl` at every lift of this point. Substituting the torus equality
matches the two sets of lifts. The unique positive representative theorem
in `mwParameters` therefore gives existence and uniqueness of $q$.
`Comparison.phi_inv` computes the inverse image of the class of the changed
pair using this $q$. Applying $C'.\mathrm{phi}$ and using `Comparison.phi_mk`
at the source proves the asserted equality on classes.

## Commutation on the quotient

`square_on_classes` uses quotient induction on an arbitrary descent class.
For a representative with cocycle $\omega$, the two paths have the same
torus value by hypothesis. Write $\rho$ for the common Galois restriction
and $c_g$ for the local endoscopic shift. Removing the two trivial vertical
shifts and expanding the Weyl homomorphism gives

$$
  s_W(f_W(\omega(\rho(\sigma))))\,s_W(c_f(\rho(\sigma)))
  =g_W(r_W(\omega(\rho(\sigma))))\,c_g(\sigma)
$$

by compatibility of the embeddings and shifts. `Pair.classOf_eq_iff` now
applies with both conjugator and left correction equal to one. Taking the
input class to be $C.\mathrm{phi}(z)$ proves the square for every $z$,
including parameters for which no rational representative is given.

The cited volume is `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
