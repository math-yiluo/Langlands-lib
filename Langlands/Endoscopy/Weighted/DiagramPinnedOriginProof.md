# Proof of the diagram origin from the integral pinning

`diagramPinnedOrigin` proves `DiagramPinnedOriginStatement`. It is the
computation behind Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §1.10, p. 117, and §2.1, p. 122. There the correction of the
pinning over $F^{\mathrm{nr}}$ turns into a central cocycle and a
geometric origin. The Lean proof sets
$$
z(\sigma)=t\,\sigma(t)^{-1},\qquad \delta=i(t)\,o,\qquad x=i(t)^{-1},
$$
with $t$ the reference torus point lifting the correction $t_0$, and
checks every field of `DiagramCentralCocycle` and `DiagramOrigin` from
three facts about $t_0$. The helper lemmas are in the namespace
`DiagramPinnedOriginProof`. Their unfolded form, with the local
definitions of the statement made explicit, is `origin_exists`.

## Points over the maximal unramified extension

`geometric H` sends a point of `baseChanged F L₀ H` over
$L_0=F^{\mathrm{nr}}$ to a geometric point of `H`. It composes
`baseChangeCoeffEquiv` with the map induced by
$L_0\to F^{\mathrm{sep}}$, so `unramifiedUnit` is by definition the image
under `geometric` of the integral points of the unramified base change.
The basic properties are:

- `geometric_map`: naturality in homomorphisms of group schemes, from
  `baseChangeCoeffEquiv_map` and `affinePointsTarget_naturality`;
- `smul_geometric`: $\sigma\cdot$`geometric H x` is the geometric point
  of the conjugate of `x` by the restriction of $\sigma$ to $L_0$, from
  `baseChangeCoeffEquiv_rationalConjugate` and
  `AlgEquiv.restrictNormal_commutes`;
- `inertia_smul_geometric`: inertia fixes these points, because it fixes
  $L_0$ pointwise (`mem_inertiaFixedField_iff`);
- `affineBaseChangeEquiv_constantPoint`: under
  `GroupScheme.Lie.affineBaseChangeEquiv`, the constant point of a point
  over $L_0$ is its geometric point.

The lemmas `target_smul`, `target_injective`, `target_surjective`,
`target_comp` and `target_comm` record that homomorphisms commute with the
Galois action on geometric points, that monomorphisms are injective and
isomorphisms surjective on them, and that commutative squares commute on
them.

## The correction on geometric points

Write $t_0$ for `correction T`. This is the geometric point of the
image in $G$ of the pinning point `T.pinning.t`, and it agrees by
definition with the point `t₀` of the statement.

- `pinned_action`: for every geometric point $x$ of $G$,
  $\theta(x)=t_0\,\delta(x)\,t_0^{-1}$, where $\theta$ is the pinned
  automorphism `T.pinning.θ` and $\delta$ is `T.δ`. Over $L_0$,
  `T.pinning.lift` and `T.pinning.correction` express the base change of
  $\theta$ as the base change of $\delta$ followed by `innerIso` of the
  correction. Every geometric point is in the image of
  `affineBaseChangeEquiv`, which turns composition with `innerIso` into
  conjugation (`comp_innerIso_hom`). The constant point there is $t_0$
  by `affineBaseChangeEquiv_constantPoint`.
- `correction_central`: $t_0\,\sigma(t_0)^{-1}$ is central. This is the
  group lemma `central_of_conj`. If $s$ and $f$ are surjective
  endomorphisms, $f=\mathrm{int}(t)\circ g$, and $s$ commutes with $f$
  and $g$, then $s(t)t^{-1}$ is central. Apply it with $s$ the action of
  $\sigma$, $f=\theta$ and $g=\delta$ on geometric points. Both commute
  with $\sigma$ by `target_smul`, and $\theta$ is surjective since it is
  an automorphism.
- `correction_pow`: if `ChartOrderBound T b` holds, then
  $(t_0\,\sigma(t_0)^{-1})^b=1$. Transport the bound over $L_0$ by
  `geometric` and `smul_geometric`, and pass to the inverse.
- `correction_mem`: $t_0$ lies in `unramifiedUnit T.ambient`, by
  `T.pinning.t_integral`.

## The reference torus point

`torusPoint T e` is the geometric point of the image of `T.pinning.t`
under $e^{-1}$, where $e$ identifies the base change of the reference
torus with the pinning torus. `torusPoint_map` shows
$m(i(t))=t_0$. By `geometric_map` this reduces to an identity of points
over $L_0$. It follows from the hypothesis on $e$, from
`T.pinning.inclusion` and from `comp_groupHom_comp`. `torusPoint_inertia`
says that inertia fixes $t$. The rest of the proof uses only these two
properties of $t$.

The inclusion $m$ is a monomorphism (`TwistedLeviModel.mono_hom`), and so
is $i$ by `IsClosedSubgroup.mono_overHom` for the maximal torus. Both are
therefore injective on geometric points.

## The cocycle

The cocycle identity for $z(\sigma)=t\,\sigma(t)^{-1}$ is a group
calculation. By `target_smul` and `torusPoint_map`,
$$
m\bigl(i(z(\sigma))\bigr)=t_0\,\sigma(t_0)^{-1}.
$$
Every field of `DiagramCentralCocycle` follows:

- `center`: injectivity of $m$ and `correction_central` show that
  $i(z(\sigma))$ commutes with every geometric point of the Levi.
- `centerH`: the same image is central in $G$, so the hypothesis
  `DiagramReference.MapsCenter` applies (`target_comp`).
- `tame`: `corootCorrection` gives `ChartOrderBound T b` with $b$ the
  order of the Weyl group. Then `correction_pow` and injectivity of
  $m\circ i$ give $z(\sigma)^b=1$, and the bound supplies $0<b$ and
  coprimality with the residue characteristic.
- `unramified`: inertia fixes $t$.
- `continuous`: $\sigma\mapsto\sigma(i(t))$ is locally constant by
  `LocalDuality.InnerFormGalois.isLocallyConstant_smul`, applied to the
  affine smooth Levi. Since $\sigma(i(t))=i(\sigma(t))$ and $i$ is
  injective, $z$ is this map followed by
  $y\mapsto t\,(i^{-1}(y))^{-1}$, with `Function.invFun` as $i^{-1}$.

## The origin

- For `action`, write $\theta_D$ for the Levi automorphism `D.θ`.
  By `TwistedSpace.ad_left`, $\mathrm{ad}(i(t)o)$ acts by `T.δM`
  followed by conjugation by $i(t)$. For each geometric Levi point $y$,
  `T.preserves`, $m(i(t))=t_0$ and `pinned_action` give
  $m(\mathrm{ad}(i(t)o)(y))=t_0\,\delta(m(y))\,t_0^{-1}=\theta(m(y))$.
  The hypothesis $\theta\circ m=m\circ\theta_D$ identifies this last
  point with $m(\theta_D(y))$. Injectivity of $m$ gives the desired action.
- `tame`: take $n$ the order of `T.pinning.θ`. It is positive because
  the automorphism has finite order, and `ChartOrderBound` makes it prime
  to the residue characteristic. `CentralizerModelReduction.aut_pow_comm`
  gives $\theta^n\circ m=m\circ\theta_D^n$. Since $\theta^n=1$, this
  yields $m=m\circ\theta_D^n$. Cancelling the monomorphism $m$
  (`eq_of_comp_eq_of_mono`) gives $\theta_D^n=1$.
- `unit`: the Levi model includes into the ambient model through the
  parabolic, as a closed subgroup (`T.factor`, the Levi being closed in
  the parabolic and `relativeParabolicClosed`). Hence
  `unramifiedUnit_eq_comap` describes `unramifiedUnit T.levi` as the
  preimage of `unramifiedUnit T.ambient`. Since $m(i(t))=t_0$,
  `correction_mem` puts $i(t)$, and so $x=i(t)^{-1}$, in
  `unramifiedUnit D.M`.
- `rational`: centrality of $i(z(\sigma))$ turns
  $\sigma(x)=i(z(\sigma))\,x$ into
  $\sigma(i(t))^{-1}=i(t)^{-1}\,i(t)\,\sigma(i(t))^{-1}$.
- `originAut` is `T.δM`. `originAction` holds because $x\delta=o$, by
  `TwistedSpace.mul_left` and `TwistedSpace.one_left`. `integral` is
  witnessed by the model isomorphism `T.actM`.

Finally $t$ lies in `unramifiedUnit D.Q`. The last component of
`D.modelT` describes this subgroup as the preimage under $i$ of
`unramifiedUnit D.M`.

## The rational coset and the unit test

`rationalMap_range` identifies the image of `twistRationalMap F D.G` with
the Galois fixed geometric points, by
`GaloisPoint.mem_range_extend_iff_algebraic`. A point of `C` is
$w\delta=(w\,i(t))o$, and simple transitivity identifies its membership
in the rational coset of $o$ with rationality of $w\,i(t)$. Expand
$\sigma(w\,i(t))=w\,i(t)$ and move the central element $i(z(\sigma))$
past $w$. This is equivalent to $\sigma(w)=i(z(\sigma))\,w$, which is
`DiagramCentralCocycle.Rational` for the coordinate $w$.

For $a\in M(F)$ the coordinate of $r(a)o$ at $\delta$ is
$r(a)\,i(t)^{-1}$. Since $i(t)^{-1}$ is a unit, this coordinate lies in
`unramifiedUnit D.M` exactly when $r(a)$ does. On the ambient side,
simple transitivity reduces membership of $m(a)\,\mathrm{U.origin}$ in
the twisted hyperspecial coset to $m(a)\in$`U.K`. By `T.levelM` and
`D.M = T.levi` this means that $a$ is integral for `D.M`. The first
component of `unramifiedUnitLang` writes these integral points as the
preimage of `unramifiedUnit D.M` under `twistRationalMap`.
