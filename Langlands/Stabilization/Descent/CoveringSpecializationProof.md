# Stable pullback at the marked identity

`coveringSpecialization` proves [CoveringSpecializationStatement](CoveringSpecialization.md).
The application is the pullback formula in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9, p. 832.
Write $H=\bar H$ and $U=\bar H_{\rm SC}$. The coefficient on $U$ in the
first chart uses local identity classes, while the covering comparison
uses global parameters on both sides. We first reconcile these descriptions.

## Localization at the identity

Let $m$ be the marked pair and suppose `AtIdentity` holds for $O$. Then
$[m]$ lies in the fibre of $\chi_V(O)$. Take any pair $p$ whose class
belongs to the same fibre. Choose a place $v$ where the torus parameter
map $g$ is injective. The restriction of VII.1.4, p. 757, is encoded with
a surjective Weyl map. Equivariance and the marking therefore imply that
every local Weyl element fixes $g(\mu_m)$. Equality of the two localized
classes at $v$ implies $g(\mu_p)=g(\mu_m)$ by `Pair.mu_of_class_eq` in
[ExceptionalParametersProof](ExceptionalParametersProof.md). Indeed, equality
to a fixed coordinate is invariant under the Weyl action and so descends
to classes. Injectivity now gives $\mu_p=\mu_m$.

At the marked identity every root is outside type 3 and its norm takes
the value one. Thus the reflections in the definition of $W(\mu_m)$
generate the full Weyl group. In the equivalence of VII.1.1, pp. 749–750,
take the conjugating element to be one. For each $\sigma$ the correction
$\omega_m(\sigma)\omega_p(\sigma)^{-1}$ belongs to $W(\mu_m)$, so
`Pair.same_class_at_centre` gives $[p]=[m]$. This proves `identity_fibre`.

Upstairs, apply [parameterLocalization](ParameterLocalizationProof.md),
VII.1.12(iii), pp. 772–774, with the rational and endoscopic localization
hypotheses of `Model`. The sum giving `Ordinary.unipotent` at the local
identity tuple has exactly the one term just found. Downstairs, `Model.point`
identifies the marked point with the identity of the occurrence. The
marking's `parameter` equality therefore identifies the downstairs
coefficient on the chosen lift with the occurrence's unipotent form.

## The two appearances of the Haar factor

Let $c=\prod_{v\in V}dg_v(K_v)$ in complex scalars. Each compact $K_v$
has nonempty interior, so its Haar mass is positive and finite. Hence
$c\ne 0$. Write $q_U,q_H$ for projection from ordinary to stable classes,
$s_H$ for the chosen section, $p$ for `Model.pull` and $b$ for `B.pull`.
By surjectivity of the ordinary quotient map, the raw chart hypothesis gives
$D(q_U t)=c\,SA^U_{\rm unip}(t)$ for every ordinary class $t$, with $D=$ `B.D`.
For a stable class $f$ downstairs take $t=p(s_H f)$. Then `Model.projects`
and $q_H s_H f=f$ give

$$
 c\,SA^U_{\rm unip}(p(s_H f))=D(q_U p(s_H f))=c\,D(b f).
$$

Cancel $c$ and apply the assumed [stable covering comparison](CoveringStable.md)
on ordinary classes to $s_H f$. The family and its realized levels supply
the comparison at the chosen pair, with $\tau'(H)=\tau(H)$ and $\tau'(U)=1$.
Using the two identifications above gives

$$
 D(b f)=\tau(H)^{-1}SA^H_{\rm unip}(f).
$$

Here the inverse follows VII.4.6, proposition and (1), p. 809, and its
specialization on p. 832. The last display of the proof on p. 811 omits
the inverse on the left. The modified Tamagawa numbers and the compatibility
of measures expressed by `projects` are inputs to this calculation.
