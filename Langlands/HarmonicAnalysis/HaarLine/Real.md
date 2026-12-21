# Haar lines for regular real orbital integrals

Let `R : RealReductiveGroup A G` satisfy `R.IsConnectedRealPoints`. Write $G_0$ for `R.zeroGroup` and let $\gamma\in G_0$ satisfy `R.IsRegular (γ : G)`. Write $Z$ for its **full centralizer** in $G_0$, represented by `twistedCentralizer (MonoidHom.id R.zeroGroup) γ`. All measures use the Borel structures of the group, subgroup and left coset space. The tests here are continuous compactly supported complex functions. The dual spaces and tensor products are algebraic.

This is an application of the measure conventions in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), I.2.4 pp. 34–35 and I.3.1 pp. 56–57, with the dual factors for real orbital distributions in V.1.2 p. 469 and V.1.3 pp. 474–475. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. The construction specializes the measure factors to the ordinary [real orbital integral](../../Representation/RealReductive/OrbitalIntegral.md) in the Library. Its integral has no discriminant factor. It concerns regular elements and makes no assertion about convergence at singular elements or about a topology on distributions.

## The intrinsic map

In the [coordinate model](../../Analysis/Local/HaarLine.md), `Langlands.HaarLine.realOrbital` is the unique complex linear map

$$
  O_\gamma:C_c(G_0,\mathbb C)\otimes\operatorname{Mes}(G_0)
       \longrightarrow \operatorname{Mes}(Z),\qquad
  f\otimes[\mu]\longmapsto
  \left(\int_{Z\backslash G_0}f(x^{-1}\gamma x)\,d\nu(\dot x)\right)[\delta].
$$

Here $\mu,\delta$ are arbitrary Haar measures on $G_0,Z$ and $\nu$ is compatible with them in the sense of the Weil formula in `IsCompatible`. We write $O_m(f)$ for the scalar integral for `m : OrbitalMeasureData μ γ` with `m.centralizer` equal to $\delta$ and `m.quotient` equal to $\nu$.

* `exists_realOrbitalMeasureData` starts from [regular centralizer normalization](../../Representation/RealReductive/CartanOrbitalNormalization.md). There the finite index of the commutative Cartan gives unimodularity of the centralizer, and the group is unimodular. Haar uniqueness transfers right invariance to the prescribed $\delta$. The [quotient change formula](Quotient.md) transports the compatible measure. The centralizer is closed, so it inherits local compactness and second countability.
* `realOrbit_hasCompactSupport` uses the Cartan of the fixed Lie algebra of $\gamma$. The Cartan contains $\gamma$ and commutes with it. Apply the [compact support bound](../../Representation/RealReductive/CartanOrbitalContinuity.md) to the singleton $\{\gamma\}$ and the closed support of the test. The compact set obtained on the Cartan quotient projects continuously to the centralizer quotient. On representatives the orbit functions agree, so the image contains the support there. The centralizer quotient is Hausdorff. The descended function is continuous by the quotient topology, and regularity of $\nu$ gives finiteness on compact sets. Thus `integrable_realOrbit` gives absolute convergence, allowing addition under the integral in `realOrbitalLinear`.
* For two data sets write $a=c(\mu',\mu)$ and $b=c(\delta',\delta)$ for the positive Haar ratios. `realOrbital_haar_change` applies quotient scaling to get $O_{m'}(f)=(a/b)O_m(f)$. `realOrbitalOf` uses the test coordinate of $\mu$ and returns the result in the basis $[\delta]$. By linearity the input $f\otimes[\mu']$ gives $a O_m(f)[\delta]$, equal to $O_{m'}(f)[\delta']$ since $[\delta']=b[\delta]$. This proves `realOrbitalOf_tmul`. The initial choice in `realOrbital` therefore gives `realOrbital_tmul` for every compatible pair. Expansion in any single Haar basis followed by tensor extensionality proves `realOrbital_unique` and `realOrbitalOf_eq`.

## Pairing and invariance

For $\varphi\in\operatorname{Mes}(Z)^*$ and a tensor $t$ with test coordinate $t_\mu$, `realOrbital_contraction` gives

$$
 \varphi(O_\gamma(t))=\varphi([\delta])\,O_m(t_\mu).
$$

The dual coordinate gains $b$, the scalar orbital integral gains $a/b$ on a fixed test, and the test coordinate gains $a^{-1}$. In `realOrbital_pairing` the ambient distribution tensor is $(\varphi([\delta]) O_m)\otimes [\mu]^*$, where $[\mu]^*$ takes value one on $[\mu]$. Substituting that value in `pairing` gives precisely the displayed scalar.

`realTestConj g` pulls a test back along $y\mapsto g^{-1}yg$. On the quotient integrand this is right translation by $g$. Compatibility makes this translation measure preserving. `orbitalIntegralOn_conj` applies change of variables, and `realOrbital_conj` uses uniqueness to obtain invariance of the intrinsic map on all tensors.
