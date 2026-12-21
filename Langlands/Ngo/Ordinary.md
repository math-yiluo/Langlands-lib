# The ordinary fundamental lemma for Lie algebras

`Langlands.Ngo.OrdinaryStatement` states the equality of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), Theorem 1.11.1, printed pp. 21–22. For every `OrdinaryPair` it asserts `OrdinaryPair.Comparison`, namely

\[
 O_a^\kappa(1_{\mathfrak g(\mathcal O)},dt)
 = q^{\operatorname{ord}(a_H^* R_H^G)}
   SO_{a_H}(1_{\mathfrak h(\mathcal O)},du).
\]

Here $du$ is the image of $dt$ under the endoscopic identification. This is the unweighted comparison for the two Lie lattices. The module states the comparison and does not prove it.

## Local data

* `OrdinaryPair` uses a nonarchimedean local field $F$ with a chosen $k$-algebra coordinate $\mathcal O_F\simeq k[[t]]$ for finite $k$. Thus $q=\#k$. The finite field rules out the characteristic-zero alternative of `GoodCharacteristic`. The bound is $p>2h_G$ from §1.1, p. 8, with $h_G$ one plus the maximum root height for nonempty root system and zero for tori. See `IsKappaBase.goodCharacteristic` for the inherited bound on $H$.
* The outer torsor $\rho$ over the disc describes the unramified quasi-split form. `TorsorDatum` gives the dual element $\kappa$, the positive subsystem for $H$, and the reduction to $\pi_0(\kappa)$. `Associated` realizes the outer torsor for $H$ from this same reduction. These are the torsor coordinates of §§1.8–1.9. The based root data govern the pinned actions on the actual integral group models via `Nonstandard.PinnedOrbit`.
* `section₀` is $a_H$ over the integers and `c` is its restriction to $F$. The transfer $\nu$ is given in every common frame by inclusion of invariants. Only the generic image $a=\nu(c)$ must be regular semisimple. No ellipticity condition occurs.

## Normalizations

`KostantOrbit` realizes the sections and their stabilizers on both sides. Its point equation uses the differential of the integral model identification. Its `normalized` field specifies the cameral evaluation by the split comparison on regular semisimple points. The `coordinates` field identifies the generic Kostant centralizer with the cameral torus by this evaluation. Finally `inclusion` says that the orbit's stabilizer identification and the inverse cameral chart give the same morphism from that torus into the integral model after projection from the generic fibre. This fixes the identification used to pull back transporter classes in §§1.5–1.7.

`OrdinaryPair.Lift` takes a point over the chosen separable closure on the endoscopic side with a frame of the reducing torsor. `ambientFrame` keeps the same split Cartan point and changes the parameter by transfer. `HasCharacter` requires that in the cocharacter chart at that lift, the local duality character on $H^1(F,J_a)$ is the one given by $\kappa$ (§1.6.3 and Remark 1.9.3). `Matching` requires literal pushforward of the Haar measure by an isomorphism agreeing in all common frames (Lemma 1.9.2).

`kappaLieIntegral` and `ReductiveLieOrbit.orbital` use the inverse adjoint translates of the two integral Lie tests, ambient integral group volume one and compatible quotient measures on the left quotients. The ambient sum uses the transporter from the Kostant point and the specified character as in Definition 1.7.1, p. 16. The endoscopic sum is stable.

For every frame over $\bar k[[t]]$ and every choice of one root in each opposite pair outside $H$, `resultant` evaluates the invariant product of the corresponding root differentials at the integral parameter in that frame (Lemma 1.10.2 and §1.10.3, pp. 20–21). The exponent uses the order of that power series, converted to a natural number. Generic regularity is essential for finiteness of this order. The sign and the side of the factor agree with §1.11.3, where $\nu^*D_G=D_H+2R_H^G$.

The statement quantifies over realizations of these data and compares all compatible choices. It does not assert existence of models, charts, characters, or matching measures. It does not include a transfer to mixed characteristic, other test functions, or the group version.
