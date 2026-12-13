# Spherical function and length on the identity component

These comparisons give the two weights needed to restrict a Schwartz
function in the vanishing argument of Wallach, *Real Reductive Groups I*
(1988), §7.6.6, printed p. 257. Write $H=G^\circ$ and let $J,K$ be the
chosen maximal compact subgroups of $H,G$. The dagger criterion defines
`identityComponentCompactInclusion` from $J$ into $K$. A Cartan
decomposition in $H$ therefore gives one in $G$ with the same noncompact
factor and the same trace norm. This proves `cartanLength_identityComponent`.

For $x\in H$, average $w_d(kjx)$ over $J$ and $K$ with probability Haar
measures. The Iwasawa weight is continuous and both groups are compact,
so the integrals commute. Averaging over $K$ first gives $\Xi_G(jx)$,
which equals $\Xi_G(x)$ by compact invariance. For fixed $k$, the Lie
algebra identification followed by $\operatorname{Ad}(k)$ preserves the
noncompact summand and intertwines exponentiation with conjugation by
$k$. Thus `exists_iwasawaWeight_transport` gives coordinates $e_k$ on
$H$ with $w_d(kjx)=w_{e_k}(jx)$. Averaging over $J$ first yields
$\Xi_H(x)$ by independence of the Iwasawa coordinates. The equality of
the two averages proves `sphericalXi_identityComponent`.
