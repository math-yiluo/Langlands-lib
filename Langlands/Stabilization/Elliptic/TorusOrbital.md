# Stable orbital integrals on a commutative group

Let $F$ be a number field and $G$ a group scheme over $\operatorname{Spec}F$ whose points commute: for every test object $T$ over $\operatorname{Spec}F$ and all $x,y\colon T\to G$ one has $xy=yx$. This is the hypothesis `hc` of every result below. The module evaluates the stable orbital integral `RegularOrbitalData.stableOrbital` of [regular orbital data](RegularOrbitalData.md) for the identity identification `InnerIdentification.refl G`. On a commutative group conjugation is trivial, so each stable class is a single point, its centralizer is the whole group, and an orbital integral is a point value multiplied by a volume. The result is

$$\mathrm{SO}_z(f)=\frac{\operatorname{vol}(G(F)\backslash G(\mathbb A)^1)\cdot f(z)}{\tau_1(T_z)},$$

where $z$ is the rational representative of the stable class seen in $G(\mathbb A)$, $T_z$ is its torus, and $\tau_1(T_z)$ is `Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a)`.

## Centralizers and classes

- `pointCentralizer_eq_top`: every point centralizer `G.pointCentralizer x` is the whole group.
- `isIso_inclusion`: for a strongly regular representative `r : StrongRepresentative F G` the inclusion `r.a.inclusion` of its torus is an isomorphism. The torus represents the centralizer of the point, which is everything, so the identity of $G$ factors through the inclusion. The inclusion is then a split epimorphism and a monomorphism of objects over $\operatorname{Spec}F$, hence an isomorphism, and the forgetful functors from group objects to monoid objects to objects reflect isomorphisms.
- `inclusionIso hc r : r.a.torus.toGrp ≅ G` is this isomorphism, with `inclusionIso_hom` recording that its underlying map is `r.a.inclusion`.
- `conj_eq` and `conj_eq'` say that $gxg^{-1}=x$ and $g^{-1}xg=x$ for points of $G$, and `mk_eq_mk_iff` says that two points are conjugate exactly when they are equal.
- `fromAdeles_mk` computes `fromAdeles` on the class of an adelic point $y$: it is the class of the image of $y$ over the geometric adeles $\overline F\otimes_F\mathbb A$.
- `repClass z` is the rational class of the representative `z.rep.element` in the fibre of its stable class, and `localize_repClass` computes its localization: the class of `extendSection F G (Adeles F) z.rep.element`.
- `eq_extendSection`: every point of the adelic locus `adelicLocus F G ((InnerIdentification.refl G).image z)` equals `extendSection F G (Adeles F) z.rep.element`. Two such points have the same class over the geometric adeles, so they are equal there by `mk_eq_mk_iff`. The map from adelic points to points over the geometric adeles is injective because $\mathbb A\to\overline F\otimes_F\mathbb A$ is (`CocharacterDatum.affineMap_injective`).
- `uniqueClasses`: the adelic classes in the stable class form a one-point type, whose element is the localization of `repClass z`.

## Orbital integrals and volumes

- `orbitalValue_eq`: for regular orbital measures with the identity twisting, the orbital integral of $f$ at a point $x$ of the locus is the total mass of the quotient measure at $x$ times $f(x)$. The function on the quotient by the centralizer that is integrated is the constant $f(x)$, because $g^{-1}xg=x$.
- `carried_val`: the identification $\varphi$ of the torus points with the centralizer supplied by `InnerIdentification.Carried` is the map on adelic points induced by `inclusionIso hc z.rep` (`AdelicVolumeTransport.adelicIso`). The conjugating element over the geometric adeles acts trivially, and the map from adelic points to points over the geometric adeles is injective (`TensorGaloisPoint.extend_injective`).
- `covolume_eq`: for `m : RegularOrbitalData (InnerIdentification.refl G)` and a point $x$ of the locus of $z$,
  $$\operatorname{covolume}(dg)=\operatorname{mass}(\nu_x)\cdot\operatorname{covolume}(dt_z),$$
  where $\nu_x$ is the quotient measure `(m.measures z).quotient x` and `mass` is the total mass (`Measure.real` of the whole space). The centralizer measure is the image of the torus measure $dt_z$ under $\varphi$ (`carried_val`). The integration formula of the compatible measures and the invariance of the centralizer measure under translation give, for continuous compactly supported $f$,
  $$\int_{G(\mathbb A)}f\,dg=\operatorname{mass}(\nu_x)\int_{G(\mathbb A)}f\,d\mu,$$
  where $\mu$ is the image of $dt_z$ under the isomorphism of adelic points induced by `inclusionIso hc z.rep`. Both $dg$ and $\mu$ are Haar measures, so $dg$ is the Haar scalar factor times $\mu$ (`Measure.isMulLeftInvariant_eq_smul`). Comparing integrals of a continuous nonnegative function with compact support that is positive at $1$ (`Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos`) shows that the factor is $\operatorname{mass}(\nu_x)$. `AdelicVolumeTransport.covolume_eq_of_full_eq` then converts the equality of full measures into the equality of covolumes.

## The stable orbital integral

`stableOrbital_eq`: for `m : RegularOrbitalData (InnerIdentification.refl G)`, a function `f : AdelicGroupPoints F G → ℂ` and `z : StrongClass F G`,

```
m.stableOrbital f z = (m.dg.covolume : ℂ) * f (extendSection F G (Adeles F) z.rep.element) /
  (Coefficient.tauOne (torusAction z.rep.a) (torusAction_open z.rep.a) : ℂ)
```

The stable orbital integral is a finite sum over adelic classes of `normalized` orbital integrals $\operatorname{covolume}(dt_z)\cdot O_a(f)/\tau_1$. By `uniqueClasses` the sum has one term. By `orbitalValue_eq` and `eq_extendSection` its orbital integral is $\operatorname{mass}(\nu_x)\cdot f(z)$, and by `covolume_eq` the product $\operatorname{covolume}(dt_z)\operatorname{mass}(\nu_x)$ is $\operatorname{covolume}(dg)$.

## Provenance

These are internal computations with the conventions of `RegularOrbitalData`. The mathematical content is the elementary fact that on a commutative group (for instance the norm-one torus of a quadratic extension) the orbital integral of a point is its value times the volume of the quotient of the group by itself, so that the normalization by the torus covolume reduces to the covolume of the group.
