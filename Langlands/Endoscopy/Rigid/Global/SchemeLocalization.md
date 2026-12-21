# Localization of rigid cohomology for group schemes

T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6, pp. 42–44, (3.18)–(3.20), uses the embedding of geometric point groups
at $v$ when forming the local cocycle. This page describes the realization of
that step using group schemes over $F$ and their pullbacks to $F_v$.

For a homomorphism $z:Z\to G$, `Global.SchemeRigidH1` uses
[global rigid cohomology](Cohomology.md) with coefficients in $G(\bar F)$
and subgroup the image of $Z(\bar F)$. This includes the case of a finite
central subgroup. `atCompletion` pulls $z$ back to $\operatorname{Spec} F_v$.
The codomain of `schemeLocalization` is exactly the
[local `Rigid.SchemeRigidH1`](../Cohomology.md) for this pullback.

The map `localizePoint` first applies $G$ to the chosen embedding
$j:\bar F\to\overline{F_v}$ on affine test algebras. It then uses the inverse
of [`coefficientBaseChangeEquiv`](../../../GroupScheme/GaloisPointRationalTower.md)
to view the result as a point of $G_{F_v}$. Two compatibilities give the
[coefficient map](Localization.md).

* For local $\sigma$, the identity $j\circ D(\sigma)=\sigma\circ j$ for the
  decomposition map $D$ gives equivariance. The proof uses compatibility of
  the base change equivalence with coefficient automorphisms and functoriality
  of affine points (`localizePoint_smul`).
* Composition with $z$ commutes with the pullback comparison by naturality
  of the first projection. On affine test algebras the corresponding equality
  is associativity of composition (`localizePoint_target`). Thus the image of
  $Z(\bar F)$ maps into the image of $Z_{F_v}(\overline{F_v})$.

For a fixed localizing map $L:W_v\to E$, the resulting map on cohomology
sends a cocycle $a$ to $w\mapsto\mathrm{localizePoint}(a(L(w)))$. For
central $z$, `schemeRestriction_localization` proves that restricting this
class to the local band agrees with localizing its global restriction. It
uses stability of centrality under base change and `restriction_localization`.
