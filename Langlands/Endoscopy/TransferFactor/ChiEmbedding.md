# χ-data embeddings of the L-group of a maximal torus

This module states the constructions of Langlands–Shelstad, *On the definition of
transfer factors* (Math. Ann. 278, 1987), §§2.5–2.6. From χ-data for the Galois
action on the roots of a maximal torus $T$, LS build a cochain $r_p$ of the Weil
group in $\hat T$. With a Γ-splitting of $\hat G$ and the dual Tits section, they
then define an admissible embedding $\xi_T\colon{}^LT\to{}^LG$,
$$\xi_T(w)=r_p(w)\,n(\omega_T(\sigma))\times w .$$
These embeddings enter the term $\Delta_{III_2}$ (module
`Langlands.Endoscopy.TransferFactor.DeltaIIITwo`).

## Setting

- $W$ is a group (the Weil group $W_F$) with a homomorphism $q\colon W\to\Gamma$ to
  the Galois group. LS work with the relative Weil group $W_{L/F}$ of a finite Galois
  extension splitting $T$. Here $W$ is arbitrary, and orbits and cosets are taken for
  $W$ acting through $q$.
- $X$ is the character lattice $X^*(T)$ and $Y$ the cocharacter lattice $X_*(T)$, with
  Galois actions $\rho_X$, $\rho_Y$ (`Representation ℤ Γ X`). The dual torus is
  $\hat T=\operatorname{Hom}(Y,\mathbb C^\times)$ (`Multiplicative Y →* ℂˣ`), the
  convention of `Langlands.Endoscopy.LocalDuality` and of
  `Langlands.Endoscopy.Data.TorusElement`. The roots and coroots of $T$ form a Mathlib
  root pairing `P : RootPairing ι ℤ X Y`. A base `b : P.Base` corresponds to a Borel
  subgroup $B\supset T$.
- The L-group is a matrix model, a subgroup `grp` of $\mathrm{GL}_n(\mathbb C)\times W$
  as in `Langlands.Endoscopy.Generic.MatrixLGroup`. The dual group is
  $\{g : (g,1)\in\mathrm{grp}\}$.

## χ-data on the Weil group (LS §2.5)

- `plusStabilizer q ρ α` and `pmStabilizer q ρ α` are $W_{+\alpha}$ and $W_{\pm\alpha}$:
  the elements of $W$ whose image in $\Gamma$ fixes $\alpha$, respectively sends
  $\alpha$ to $\pm\alpha$.
- `IsWeilChiDatum q ρ R χ` says that $\chi\colon X\to W\to\mathbb C^\times$ is a set of
  χ-data for the finite set $R$:
  - (i) `map_mul`: each $\chi_\alpha$, $\alpha\in R$, is multiplicative on
    $W_{+\alpha}$;
  - (ii) `neg` and `galois`: $\chi_{-\alpha}=\chi_\alpha^{-1}$ and
    $\chi_{\sigma\alpha}(wvw^{-1})=\chi_\alpha(v)$ for $v\in W_{+\alpha}$ and $w$ over
    $\sigma$;
  - (iii) `symmetric`: $\chi_\alpha(v^2)=-1$ whenever $\sigma_v\alpha=-\alpha$.

  LS define $\chi_\alpha$ as a character of $F_{+\alpha}^\times$ and regard it as a
  character of $W_{+\alpha}$; here it is a character of $W_{+\alpha}$. Under reciprocity,
  restricting a character of $F_{+\alpha}^\times$ to $F_{\pm\alpha}^\times$ is the
  transfer from $W_{+\alpha}$ to $W_{\pm\alpha}$. The quadratic character of
  $F_{+\alpha}/F_{\pm\alpha}$ is the sign character of $W_{\pm\alpha}/W_{+\alpha}$. Take
  the transversal $\{1,v\}$ of $W_{+\alpha}\backslash W_{\pm\alpha}$, with
  $\sigma_v\alpha=-\alpha$. The transfer of $u\in W_{+\alpha}$ is
  $\chi_\alpha(u)\chi_\alpha(vuv^{-1})$. This equals $1$, because (ii) gives
  $\chi_\alpha(vuv^{-1})=\chi_{-\alpha}(u)=\chi_\alpha(u)^{-1}$. The transfer of $v$ is
  $\chi_\alpha(v^2)$. So,
  given (i) and (ii), LS's condition (iii) is exactly `symmetric`.
- `IsContinuousWeilChiDatum` adds continuity of each $\chi_\alpha$ on $W_{+\alpha}$.

## The cochain $r_p$ (LS §§2.4–2.5)

- `IsRightTransversalIn H A S` says that $S\subseteq A$ contains exactly one element
  of each right coset $Ha$, $a\in A$. `cosetRep H S w` is the representative of $Hw$
  in $S$. `cosetCocycle H S t w` is the element $u$ with $tw=ut'$ and $t'\in S$; this
  is LS's $u_i(w)$, defined by $w_iw=u_i(w)w_{i'}$.
- `tensorPoint pair z α` is $z\otimes\alpha\in\mathbb C^\times\otimes X$, as the
  character $y\mapsto z^{\langle\alpha,y\rangle}$ of $Y$. Here `pair` is the pairing of
  $X$ with $Y$.
- `IsChiChoice q ρ R Λ S v₀ v₁` records the choices of LS §2.5:
  - $\Lambda\subseteq R$ contains one element $\alpha$ of each pair $\pm O$ of orbits;
  - `S α` represents $W_{\pm\alpha}\backslash W$; these are LS's $w_1,\dots,w_n$,
    lifting representatives $\sigma_i$ of $\Gamma_{\pm}\backslash\Gamma$;
  - $v_0(\alpha)\in W_{+\alpha}$, and $\{v_0(\alpha),v_1(\alpha)\}$ represents
    $W_{+\alpha}\backslash W_{\pm\alpha}$. When the orbit is asymmetric this forces
    $v_1(\alpha)=v_0(\alpha)$.
- `chiSection q ρ χ α v₀ v₁ u` is $s(u)=\chi_\alpha(v_0(u))$, where
  $v_0u=v_0(u)v_{i'}$.
- `orbitCochain q ρ pair χ α S v₀ v₁ w` is
  $\prod_i s(u_i(w))\otimes\sigma_i^{-1}\alpha$, the cochain $r_p$ of LS for the pair
  $\pm O$ of orbits of $\alpha$.
- `choiceGauge q ρ Λ S` is the gauge $p$ of the choices: $p(\beta)=1$ exactly when
  $\beta=\sigma_i^{-1}\alpha$ for some $\alpha\in\Lambda$ and some $i$. A gauge is
  given by the set of elements where it takes the value $1$.
- `gaugeSign ρ pair R p₁ p₂ σ` is the 1-cochain $s_{p_1/p_2}(\sigma)$ of LS §2.4:
  $$s_{p_1/p_2}(\sigma)=\prod_{(p_1)}(-1)^\beta\prod_{(-p_2)}(-1)^\beta .$$
  The first product runs over $\beta\in R$ with
  $p_1(\beta)=1$, $p_1(\sigma^{-1}\beta)=-1$, $p_2(\beta)=p_2(\sigma^{-1}\beta)=1$. The
  second runs over $\beta$ with $p_1(\beta)=p_1(\sigma^{-1}\beta)=1$, $p_2(\beta)=-1$,
  $p_2(\sigma^{-1}\beta)=1$.
- `chiCochain q ρ pair R χ p Λ S v₀ v₁ w` is
  $r_p(w)=s_{p/p_0}(\sigma_w)\,r_{p_0}(w)$, the definition of LS §2.5 for an arbitrary
  gauge $p$. Here $p_0$ is the gauge of the choices, and $r_{p_0}$ is the product of
  the orbit cochains over $\Lambda$.

## Γ-splittings and the dual Tits section (LS §2.1, §2.6)

- `pairingRootFinset P` is the finite set of roots, and `basePositive P b` is the gauge of LS
  §2.6: $p(\alpha)=1$ exactly when the coroot $\alpha^\vee$, a root of the dual torus,
  lies in the additive monoid generated by the simple coroots of $b$.
- `IsDualRootHom grp j y u` says that $u\colon\mathbb C\to\mathrm{GL}_n(\mathbb C)$ is a
  homomorphism into the dual group with $j(t)u(c)j(t)^{-1}=u(t(y)c)$.
- `IsDualSplitting grp P b j x s₀` says that $(j,x,s_0)$ is a Γ-splitting
  $(\hat B,\mathcal T,\{X_{\alpha^\vee}\})$ of the dual group, together with the
  identification of $\mathcal T$ with $\hat T$ attached to $B$:
  - $j$ is an injective homomorphism of $\hat T$ onto a subgroup $\mathcal T$ of the
    dual group that contains its own centralizer, so $\mathcal T$ is a maximal torus;
  - a nonzero $y\in Y$ admits a nontrivial `IsDualRootHom` exactly when $y$ is a
    coroot of $P$. So the roots of $\mathcal T$ are the coroots of $T$;
  - for each simple index $i$ of $b$, `x i` is an injective root homomorphism for the
    simple coroot $\alpha_i^\vee$. It plays the role of $c\mapsto\exp(cX_{\alpha_i^\vee})$
    and fixes the root vector;
  - $w\mapsto(s_0(w),w)$ is a homomorphism into `grp`. Its conjugation action preserves
    $\mathcal T$ and permutes the simple root homomorphisms, so it preserves the
    splitting. This is the section $w\mapsto 1\times w$ of
    ${}^LG=\hat G\rtimes W$ for the action of $W$ through the splitting.

  $\hat B$ is not a separate datum. It is determined by $\mathcal T$ and the positive
  coroots of $b$.
- `IsDualSimpleTitsElement grp P j x i m` says that $m=x_i(1)\,u(-1)\,x_i(1)$ for a root
  homomorphism $u$ of $-\alpha_i^\vee$, and that $m$ acts on $\mathcal T$ as the simple
  reflection: $m\,j(t)\,m^{-1}=j(t\circ s_i^\vee)$, where $s_i^\vee$ is
  `P.coreflection i`. The last condition normalizes $u$. This is the Tits element
  $n(s_\alpha)$ of LS §2.1 on the dual side, as in
  `Langlands.Endoscopy.TransferFactor.TitsSection`.
- `IsDualTitsElement grp P b j x ω m` says that $m=n(s_{i_1})\cdots n(s_{i_r})$ for a
  reduced word $\omega=s_{i_1}\cdots s_{i_r}$ of minimal length in the simple
  reflections (`RootPairing.weylGroup.ofIdx`).
- `IsGaloisWeylTwist grp P b ρY q j x s₀ w ω m` says that $m$ is the Tits element of
  $\omega$ and that $\operatorname{Int}(m\,s_0(w))$ acts on $\mathcal T$ as the
  transport by $j$ of the action of $\sigma=q(w)$ on $\hat T$, $(\sigma t)(y)=t(\sigma^{-1}y)$.
  This is LS's decomposition $\sigma_T=\omega_T(\sigma)\rtimes\sigma$, so
  $\omega=\omega_T(\sigma)$.

## The χ-data embedding (LS §2.6)

`IsChiEmbedding grp P b ρX ρY q χ j x s₀ c` says that $\chi$ is a set of χ-data for
the roots, and that there are choices as in `IsChiChoice` such that for every $w$
$$c(w)=j\bigl(r_p(w)\bigr)\,n(\omega_T(\sigma))\,s_0(w),$$
with $r_p$ the cochain `chiCochain` for the gauge `basePositive P b`. Then
$w\mapsto(c(w),w)$ is LS's admissible embedding
$\xi_T(w)=r_p(w)\,n(\omega_T(\sigma))\times w$ on $W$. On $\hat T$ the embedding is $j$.

## What is not proved here

These definitions are relations, and the following facts from LS are assumed, not
proved:
- χ-data exist (LS §2.5);
- the coboundary of $r_q$ is $t_q$ (Lemma 2.5.A), and $w\mapsto(c(w),w)$ is a
  homomorphism;
- the dual Tits elements exist, represent their Weyl elements, and do not depend on
  the reduced word;
- $\xi_T$ is independent, up to $\hat T$-conjugacy, of the choices in `IsChiChoice`,
  and its dependence on the splitting, on $B$ and on the χ-data is as in
  LS §§2.6.1–2.6.3.

The comparison of these Weil-side χ-data with the χ-data on $F_{+\alpha}^\times$ of
`Langlands.Endoscopy.TransferFactor.Toral` goes through local class field theory and
is not made here.
