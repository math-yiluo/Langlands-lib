# Independence of the localizing map under local vanishing: proof

Module `Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceProof`.

Source: T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`, §3.6
pp. 43–44, diagram (3.20) and the paragraph after it: the dotted arrow is unique
up to conjugation by the band because of Proposition 3.4.5, so the localized
cocycle is well defined modulo the inflated coboundaries of the coefficient
subgroup and its class does not depend on the choice.

The theorem `localizationIndependence : LocalizationIndependence` proves the
statement `Langlands.Endoscopy.Rigid.Global.LocalizationIndependence` of
`Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceStatement`. The
vanishing of continuous $H^1(\Gamma_v, P_{\dot V})$, in the form
`LocalBandH1Vanishes ι v`, is a hypothesis of that statement and is used here
as given.

## Declarations

- `LocalizingMap.exists_difference L L'`: for two localizing maps
  $L, L' : W \to E$ there is a continuous function $q : W \to P_{\dot V}(\bar F)$
  with $\mathrm{incl}(q(w)) = L'(w)L(w)^{-1}$ for all $w$.
- `bandConjugate_of_localBandH1Vanishes hv L L'`: under `LocalBandH1Vanishes ι v`
  any two localizing maps are `BandConjugate`, that is,
  $L'(w) = \mathrm{incl}(p)^{-1} L(w)\, \mathrm{incl}(p)$ for one band element
  $p$ and all $w$.
- `localizationIndependence`: the target statement.

## Proofs

**The difference function.** Both $L(w)$ and $L'(w)$ map to
$\mathrm{decomp}_v(\mathrm{proj}_W(w))$ in $\Gamma$ (`LocalizingMap.proj_map`), so
$L'(w)L(w)^{-1}$ lies in the kernel of $\mathrm{proj}_E$, which is the image of
the band (`PExtension.range_incl`). This gives $q(w)$ by choice. The band
$P_{\dot V}(\bar F)$ is compact and the carrier of $E$ is Hausdorff, so the
continuous injection $\mathrm{incl}$ is a closed embedding
(`Continuous.isClosedEmbedding`). Hence $q$ is continuous, because
$\mathrm{incl} \circ q = L'(\cdot)L(\cdot)^{-1}$ is continuous.

**Band conjugacy.** Write $\sigma_w = \mathrm{decomp}_v(\mathrm{proj}_W(w))$.

1. *Twisted multiplicativity.* Conjugation by $L'(w)$ acts on the band through
   $\mathrm{proj}_E(L'(w)) = \sigma_w$ (`PExtension.conj_incl`). Expanding
   $L'(ww')L(ww')^{-1}$ gives
   $\mathrm{incl}(q(ww')) = \mathrm{incl}(\sigma_w q(w') \cdot q(w))$. Since the
   band is commutative and $\mathrm{incl}$ is injective,
   $q(ww') = q(w) \cdot \sigma_w q(w')$.
2. *Triviality on the kernel.* For $x$ in the local band,
   $L(\mathrm{incl}_W x) = L'(\mathrm{incl}_W x) = \mathrm{incl}(\mathrm{loc}(x))$
   (`LocalizingMap.map_incl`), so $q(\mathrm{incl}_W x) = 1$.
3. *Descent to $\Gamma_v$.* If $\mathrm{proj}_W(w) = \mathrm{proj}_W(w')$ then
   $w' = w \cdot \mathrm{incl}_W(x)$ for some $x$ (`UExtension.range_incl`), and
   steps 1 and 2 give $q(w') = q(w)$. So $c(\sigma) = q(s(\sigma))$, for any
   choice $s$ of preimages under the surjection $\mathrm{proj}_W$
   (`Function.surjInv`), satisfies $c(\mathrm{proj}_W(w)) = q(w)$ for all $w$.
4. *Continuity of $c$.* The Galois group $\Gamma_v$ is Hausdorff for the Krull
   topology (`krullTopology_t2`), and $W$ is compact. The continuous
   surjection $\mathrm{proj}_W$ is therefore a closed map and so a quotient
   map (`Continuous.isClosedMap`, `IsClosedMap.isQuotientMap`). As
   $c \circ \mathrm{proj}_W = q$ is continuous, $c$ is continuous.
5. *Cocycle identity.* Lifting $\sigma, \tau$ to $w, w'$, step 1 gives
   $c(\sigma\tau) = c(\sigma) \cdot \mathrm{decomp}_v(\sigma) c(\tau)$.
6. *Vanishing.* `LocalBandH1Vanishes ι v` applied to $c$ yields $p$ with
   $c(\sigma) = p^{-1} \cdot \mathrm{decomp}_v(\sigma) p$ for all $\sigma$. Then
   $L'(w) = \mathrm{incl}(q(w)) L(w)
   = \mathrm{incl}(p)^{-1}\, \mathrm{incl}(\sigma_w p)\, L(w)$, and
   $\mathrm{incl}(\sigma_w p) = L(w)\,\mathrm{incl}(p)\,L(w)^{-1}$ by
   `PExtension.conj_incl`, since $\mathrm{proj}_E(L(w)) = \sigma_w$. Hence
   $L'(w) = \mathrm{incl}(p)^{-1} L(w)\, \mathrm{incl}(p)$.

**The target statement.** `localizationIndependence` applies
`bandConjugate_of_localBandH1Vanishes` to obtain band conjugacy. The other two
conclusions are the Library theorems of `Langlands.Endoscopy.Rigid.Global.Localization`
for band-conjugate maps: `localizationModCenter_congr` gives equality of the
localized cocycles modulo changes by the local coefficient subgroup, and
`localization_congr` gives equality of the maps on rigid cohomology classes.
