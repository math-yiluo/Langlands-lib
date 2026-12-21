# Independence of the localizing map under local vanishing

`Langlands.Endoscopy.Rigid.Global.LocalizationIndependence` states the
implication used in T. Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6 pp. 43–44, diagram (3.20) and its explanation. The hypothesis is the
vanishing in Proposition 3.4.5 p. 35.

For the chosen place embeddings and a place $v$ of the number field,
`LocalBandH1Vanishes` says that every **continuous** crossed homomorphism
$c:\Gamma_v\to P_{\dot V}(\bar F)$ is a coboundary
$c(\sigma)=p^{-1}\operatorname{decomp}_v(\sigma)(p)$. This uses the
inverse limit topology. The [change of field](GeometricLocalization.md)
identifies these geometric points with $P_{\dot V}(\overline{F_v})$,
with the action on the former given by restriction through the decomposition
map.

Assume this vanishing. Given a global and a local extension and two
[localizing maps](Localization.md) $L,L'$ between them, the conclusion
has three parts.

1. There is one band element $p$ with $L'(w)=p^{-1}L(w)p$ for every $w$,
   using the inclusion of the band in the global extension.
2. For each compatible map of coefficient pairs and each global rigid
   cocycle the localized cocycles agree in the quotient by changes by
   the local coefficient subgroup. For the finite central Galois stable
   subgroup in §3.6 these changes are the inflations of its Galois
   coboundaries. This specifies the ambiguity before passing to full
   local rigid cohomology.
3. The two maps on rigid cohomology classes are equal.

The implication is formulated for arbitrary extensions with the specified
kernel actions and compatible coefficient maps. Existence of a localizing
map and the vanishing hypothesis are separate arithmetic assertions.
