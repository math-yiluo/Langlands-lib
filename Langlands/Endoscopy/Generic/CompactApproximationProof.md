# Proof of compact approximation

`Langlands.Endoscopy.Generic.compactApproximation` proves
`CompactApproximationStatement` at its full universe generality. For a
compact type $C=(K,η,f)$ write $P_C=ρ(f)$ for the integrated action of its
normalized inverse-character test and $W_C$ for its $η$-isotypic space
`CompactType.space`. For the sequence $C_n$ write $P_n$ and $W_n$. All
arguments about vectors are made through linear forms: two vectors of a
complex vector space agree when every linear form agrees on them
(`Module.forall_dual_apply_eq_zero_iff`).

## One compact type

The test satisfies two translation identities, both checked on $K$ and off
$K$ from the defining values of $f$: left translation by $k∈K$ multiplies
$f$ by $η(k)$, and $f(x)=η(k)f(xk)$ for all $x∈G$ (the private lemmas
`left` and `right`).

* *Image.* Since $ρ(k)P_C=ρ(λ(k)f)$ by `integratedAction_leftTranslate`,
  the left identity gives $ρ(k)P_Cw=η(k)P_Cw$, so $P_C$ maps into $W_C$
  (`inSpace`).
* *Scalar evaluation.* Let $L$ be a linear form with $L(ρ(k)w)=η(k)L(w)$
  for all $k∈K$. By `integratedAction_dual`, $L(P_Cw)$ is the integral of
  $f(x)L(ρ(x)w)$. This function equals the constant $L(w)/μ(K)$ on $K$
  and vanishes off $K$. The volume $μ(K)$ is positive because $K$ is open
  and finite because $K$ is compact, so $L(P_Cw)=L(w)$ (`eval`).
* *Retraction.* If $w∈W_C$, every linear form satisfies the hypothesis of
  the scalar evaluation, so $P_Cw=w$ (`retract`).
* *Right translation.* Right multiplication by an element of the compact
  subgroup $K$ preserves the regular Haar measure
  (`CompactFactorization.map_mul_right_eq_self_of_mem`). Changing
  variables $x↦xk$ in the scalar integral and using the right identity
  gives $P_Cρ(k)=η(k)P_C$ (`transform`).

## Several levels

Two further consequences relate different compact types.

* *Absorption* (`middle`). Suppose every $k$ of $D$'s subgroup factors as
  $uh$ with $u$ in $E$'s subgroup, $h$ in $C$'s subgroup and
  $η_D(k)=η_E(u)η_C(h)$. For $w∈W_C$ and a linear form $L$, the form
  $L∘P_E$ satisfies the hypothesis of the scalar evaluation for $D$ at $w$:
  $L(P_Eρ(u)ρ(h)w)=η_C(h)η_E(u)L(P_Ew)$ by $w∈W_C$ and right translation.
  Hence $P_EP_Dw=P_Ew$.
* *Injectivity* (`adjacent`). If $f_C*(f_D*f_C)=a f_C$ with $a≠0$, then
  $P_CP_DP_C=aP_C$ by `integratedAction_convolution`. For $0≠w∈W_C$ this
  gives $P_C P_D w=aw≠0$, so $P_Dw≠0$.

Let $N$ be a level from which the conditions of `CompactType.Stable`
hold, and fix $n≥N$ and $0≠w∈W_n$. Induction on $m≥n$ shows $P_mw≠0$
(`nonzero`). At $m=n$ this is the retraction. For the step, absorption
with the factorization of $K_{m}$ into $K_{m+1}$ and $K_n$ gives
$P_{m+1}w=P_{m+1}P_mw$, and injectivity at level $m$ applied to the
nonzero vector $P_mw∈W_m$ shows that this is nonzero.

## Separation and recovery

Let $S$ be the submodule of vectors $w$ with $P_mw=0$ for all sufficiently
large $m$ (the private `eventualKernel`). By the previous paragraph, at
all levels $n≥N$ no nonzero vector of $W_n$ lies in $S$.

For $u∈U$ and any $w$, eventually $u∈K_m$ with $η_m(u)=χ(u)$, and then
right translation gives $P_m(ρ(u)w-χ(u)w)=0$. Thus
$ρ(u)w-χ(u)w∈S$, and every linear form on $V/S$ composed with the
quotient map is a functional transforming by $χ$ under $U$
(`quotientFunctional`). If $0≠w∈W_n$ with $n≥N$, the class of $w$ in
$V/S$ is nonzero, so some linear form on $V/S$ takes the value $1$ on it
(`Module.Projective.exists_dual_eq_one`). Its pullback is a Whittaker
functional which does not vanish at $w$. This proves the separation
assertion (`separates`).

For recovery fix $v$, and by smoothness choose an open subgroup $H$
fixing $v$. At all sufficiently high levels each $k∈K_n$ is a product
$uh$ with $u∈U$, $h∈H$ and $η_n(k)=χ(u)$. Every Whittaker functional
$ℓ$ then satisfies $ℓ(ρ(k)v)=ℓ(ρ(u)v)=χ(u)ℓ(v)=η_n(k)ℓ(v)$, and the
scalar evaluation gives $ℓ(P_nv)=ℓ(v)$ simultaneously for all such $ℓ$
(`recovers`).

The four conclusions of the statement are `inSpace`, `retract`,
`separates` and `recovers`.
