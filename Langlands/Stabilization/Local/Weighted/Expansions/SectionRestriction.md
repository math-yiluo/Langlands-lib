# Restricting the induced action

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.6, pp. 336–337, use the induced representation of the
restricted Levi pair on the same space as the induction on the model.
`SectionRestrictionStatement` gives this identification in normalized
compact pictures, keeping the imaginary parameter and the change of
origin explicit. It concerns the induced action. The comparison of
standard intertwining integrals requires further information about
their measures.

Let $H$ be a Levi of $G$ and $M$ a Levi of the model $X$ over a
non-archimedean local field. The extension data $T,V$ give the ordinary
inclusions of $G,H$ in $X,M$, and twisted inclusions obtained by right
multiplication by $T.t,V.t$. `SectionInclusion` requires the following
conditions at the chosen parabolics.

* The Levi quotient map is onto and is the restriction of the ambient
  quotient. The ordinary Levi square commutes, the source radical maps
  onto the model radical, and the source compact subgroup maps into the
  model compact subgroup.
* The ratios of the chart modulus roots to their origin values agree
  along the ordinary inclusion of $H$. The twisted origin of $H$ maps
  compatibly in the two charts, with matching modulus root there.
* The model automorphism fixes the image of $G$, and the model character
  pulls back to the source character.

Fix height coordinates $e,d$ of $M,H$ and tempered pairs $τ,σ$ on them.
Let $U$ be a linear equivalence identifying the restriction of $τ$ with
$σ$, including the identity $Uτ(V.t)A_τ=A_σU$ for their twisted actions.
Restriction of a section followed by $U$ gives an equivalence $B$ of
the zero parameter pictures. This follows by factoring every model point
as a Levi point times a point of $G$ and using normalized covariance.

Given compact reconstructions and induced actions $P,Q$, take imaginary
parameters $s,t$ whose phases agree on the ordinary image of $H$.
Reconstruction followed by restriction agrees pointwise with restriction
followed by reconstruction. The equivalence intertwines the ordinary
actions of $G$. For the twisted actions the formula is

$$
B P_s(T.t)\,\mathrm{origin}_{P,s}
=\mathrm{phase}(e(\mathrm{ht}_M(V.t)),s)\,\mathrm{origin}_{Q,t} B .
$$

The extra phase comes from evaluating the Levi twist at the translated
origin in the model. It need not be one for a chosen lift of $t$.
