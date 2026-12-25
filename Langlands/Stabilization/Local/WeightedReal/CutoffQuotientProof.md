# Gluing compatible classes of compact tests

`cutoffQuotient` proves `CutoffQuotientStatement` of
`Langlands.Stabilization.Local.WeightedReal.CutoffQuotient`, the general
quotient argument behind Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.2, printed p. 469, in the passage from
$P$ to $IP$. The notation is that of `CutoffQuotient`: $D(X)$ is the space of
compact tests with the topology `testTopology`, $q:D(X)\to Q=D(X)/K$ is the
quotient map, $T_b f=(b\circ H)f$ is the cutoff coordinate `cutoffFamily`, and
$M_b$ denotes multiplication by $b\circ H$ on compact tests (`multiplyByCutoff`)
or its descent to $Q$. All cutoffs are scalar multipliers, with no measure
factor.

The proof uses three results of
`Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof`:
`testTopology_addGroup` (compact tests form an additive topological group),
`continuous_multiplyByCutoff` (each $M_b$ is continuous on $D(X)$) and
`exists_height_cutoff_on` (a height test equal to one on a given compact set).

## Realizing one coordinate from another

`mul_eq_of_cutoff_one` records that $M_bM_c=M_b$ on $D(X)$ when $c=1$ on the
closed support of $b$: off that support $b\circ H$ vanishes.

Let $\varphi$ satisfy $M_c\varphi_b=M_b\varphi_c$ for all height tests $b,c$.
Suppose $c$ equals one on the closed support of $b$. For any representative
$r$ of $\varphi_c$, `realizes_smaller_cutoffs` proves $q(M_b r)=\varphi_b$.
Indeed, take a representative $f$ of $\varphi_b$ and choose a height cutoff
$d$ equal to one on the compact image under $H$ of the closed support of $f$.
Then $M_d\varphi_b=\varphi_b$, and compatibility gives
$\varphi_b=M_d\varphi_b=M_b\varphi_d$. Hence
$M_c\varphi_b=M_cM_b\varphi_d=M_b\varphi_d=\varphi_b$, and
$q(M_br)=M_b\varphi_c=M_c\varphi_b=\varphi_b$ by compatibility again.

## Gluing the representatives

The height manifold $A$ is locally compact and σ-compact, so it has a compact
exhaustion $C_0\subseteq C_1\subseteq\cdots$ with $C_n$ in the interior of
$C_{n+1}$. `exhaustion_cutoff` gives smooth height tests $c_n$ equal to one
on $C_n$ with closed support inside $C_{n+1}$, by Mathlib's
`exists_contMDiff_support_eq_eq_one_iff`. Take $r_n$ representing
$\varphi_{c_{n+1}}$; by the previous section $q(M_br_n)=\varphi_b$ whenever
the closed support of $b$ lies in $C_{n+1}$. Define
\[
 F_0=r_0,\qquad
 F_{n+1}=r_{n+1}-M_{c_n}(r_{n+1}-F_n).
\]
`compatible_representatives` proves inductively that $q(F_n)=q(r_n)$:
after applying $M_{c_n}$, both $r_{n+1}$ and $F_n$ represent
$\varphi_{c_n}$, since the closed support of $c_n$ lies in
$C_{n+1}\subseteq C_{n+2}$, so the correction lies in $K$. Consequently
$q(M_bF_n)=\varphi_b$ whenever the closed support of $b$ lies in $C_n$. At the
same time $F_{n+1}(x)=F_n(x)$ whenever $H(x)\in C_n$, because $c_n(H(x))=1$.

In `range_quotientCutoffs` choose for each $x$ an index $n(x)$ with
$H(x)\in C_{n(x)}$ and put $g(x)=F_{n(x)}(x)$. The values of $F_k$ at $x$ are
equal for all $k$ at least any index $i$ with $H(x)\in C_i$, so two such
indices are compared through their maximum. Each height test $b$ has closed
support contained in some $C_i$, hence $T_b g=M_b F_i$ is a compact test
representing $\varphi_b$. Thus $g$ is almost compact and its class is sent
to $\varphi$, so every compatible family lies in the range. Conversely the
image of the class of $f$ is compatible because
$M_cT_bf=(c\circ H)(b\circ H)f=M_bT_cf$.

## Quotient topology

Since $K$ is closed and $D(X)$ is an additive topological group, $Q$ is
Hausdorff and $q$ is open. The map `cutoffClasses`,
$f\mapsto(q(T_bf))_b$, is continuous coordinate by coordinate, because the
topology of almost compact tests is induced by the cutoff coordinates. Its
kernel `almostCompactKernel` is therefore closed, as the preimage of the closed
point $0$ of the Hausdorff product $Q^{D(A)}$. The induced map
`quotientCutoffs` on the quotient by this kernel is continuous, and injective
by `Submodule.ker_liftQ_eq_bot`.

`inducing_quotientCutoffs` proves that the topology of the quotient is
induced from the product. Take a neighborhood of the class of an almost
compact test $f$. Its preimage under the quotient map is a neighborhood of $f$,
so it contains a neighborhood given by finitely many conditions
$T_c u\in W_c$, $c\in s$, with $W_c$ a neighborhood of $T_cf$. Choose $b$
equal to one on the union of the closed supports of the $c\in s$. Then
$M_cT_bf=T_cf$ for $c\in s$, so by `continuous_multiplyByCutoff` the set
$Z=\bigcap_{c\in s} M_c^{-1} W_c$ is a neighborhood of $T_b f$, and since $q$
is open, $q(Z)$ is a neighborhood of $q(T_b f)$. Its preimage under the
coordinate at $b$ is a neighborhood of the image of the class of $f$ in the
product.

Suppose the image of the class of $g$ lies there, so $q(T_b g)=q(w)$ for some
$w\in Z$. `correct_representative` replaces $g$ by $u=g+(w-T_bg)$, adding a
compact test in $K$. This leaves the class modulo `almostCompactKernel`
unchanged, because every multiplier $M_c$ preserves $K$, and gives
$T_cu=T_cg+M_cw-M_cT_bg=M_cw\in W_c$ for each $c\in s$. Hence the class of $g$
lies in the given neighborhood: a neighborhood in a single quotient
coordinate suffices.

Finally, the compatible families form the intersection over all $b,c$ of the
sets where the continuous maps $\varphi\mapsto M_c\varphi_b$ and
$\varphi\mapsto M_b\varphi_c$ agree. Each descended multiplier $M_b$ is
continuous on $Q$ by the universal property of the quotient topology and
`continuous_multiplyByCutoff`. These equalizers are closed because $Q$ is
Hausdorff, so the range is closed and `quotientCutoffs` is a closed
embedding.

The auxiliary lemmas assume only the hypotheses they use; `cutoffQuotient`
assumes the full hypotheses of `CutoffQuotientStatement`. Second countability
of $A$ enters through the compact exhaustion and Mathlib's smooth Urysohn
lemma.
