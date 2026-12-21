# The relative transfer factor for an inner form

Module `Langlands.Endoscopy.TransferFactor.InnerForm`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §3.4 (the term $\Delta_{III_1}$ for general $G$) and §3.7 (the
factor $\Delta$).

## Setting

$G$ is the quasi-split group (LS's $G^*$) and $G'$ is an inner form of it (LS's $G$). The
inner twist enters through its map on $K$-points, $\psi : G'(K)\simeq G(K)$, with $K$ a
separable closure of $F$. `a₀` is a choice of a simply connected cover $G_{sc}$ of the
derived group of $G$, and `choiceWithTorus a₀ i hi` (from
`Langlands.Endoscopy.TransferFactor.Relative`) is the same cover with the maximal torus
$i:T\to G$. So $T_{sc}$ and $\bar T_{sc}$ are the preimages of $T$ and $\bar T$ in one
group $G_{sc}$.

## Definitions

- `IsInnerTwistCochain F K a₀ ψ u` says that $u:\mathrm{Aut}(K/F)\to G_{sc}(K)$
  satisfies $\psi\,\sigma(\psi)^{-1}=\mathrm{Int}\,u(\sigma)$. Here
  $\sigma(\psi)=\sigma\circ\psi\circ\sigma^{-1}$, and $u(\sigma)$ acts on $G(K)$ through
  $G_{sc}(K)\to G(K)$. In symbols,
  $\psi(\sigma\,\psi^{-1}(\sigma^{-1}x)) = u(\sigma)\,x\,u(\sigma)^{-1}$ for all
  $x\in G(K)$.
- `IsRelativeInvariantCocycle F K a₀ i hi i' hi' left right ψ u γG γG' γT γT' z` takes
  $\gamma_G,\bar\gamma_G\in G'(F)$, the points $\gamma\in T(F)$ and
  $\bar\gamma\in\bar T(F)$, and maps $T_{sc}\to U$ (`left`) and $\bar T_{sc}\to U$
  (`right`). It says that there are $h,\bar h\in G_{sc}(K)$ with
  $h\psi(\gamma_G)h^{-1}=\gamma$ and $\bar h\psi(\bar\gamma_G)\bar h^{-1}=\bar\gamma$ in
  $G(K)$, and that $z(\sigma)$ is the image in $U(K)$ of
  $(v(\sigma)^{-1},\bar v(\sigma))$. Here
  $v(\sigma)=h\,u(\sigma)\,\sigma(h)^{-1}\in T_{sc}(K)$ and
  $\bar v(\sigma)=\bar h\,u(\sigma)\,\sigma(\bar h)^{-1}\in\bar T_{sc}(K)$. This is LS
  (3.4).
- `IsRelativeInvariantClass … c` says that $c\in H^1(F,U)$ (`TorusH1`) is the class
  (`lcClass`) of a locally constant such cocycle. This is
  $\mathrm{inv}\binom{\gamma_H,\gamma_G}{\bar\gamma_H,\bar\gamma_G}$.
- `IsSUElement a₀ dG dH ℓ i hi i' hi' iH iH' f f' left right sT sT' κ` says that
  $\kappa\in\hat U=\mathrm{Hom}(X_*(U_K),\mathbb C^\times)$ is the element $s_U$ of LS
  (3.4). It is attached to the admissible embeddings $f:T_H\to T$ and
  $\bar f:\bar T_H\to\bar T$ and to $s_T\in\hat T$ and $s_{\bar T}\in\hat{\bar T}$. The
  conditions are:
  - there are conjugating isomorphisms $e$, $\bar e$ of the torus of the splitting `dG`
    onto $T_K$ and $\bar T_K$, and $e_H$, $\bar e_H$ for $H$ (`IsConjugatingIso`), that
    exhibit $f$ and $\bar f$ as admissible: $f\circ e_H = e\circ\ell$ and
    $\bar f\circ\bar e_H=\bar e\circ\ell$ on cocharacters, as in `IsAdmissibleEmbedding`;
  - $\varphi=\bar e\circ e^{-1}:T_K\to\bar T_K$ restricts to a map $\varphi_{sc}$ of the
    cocharacter lattices of $T_{sc}$ and $\bar T_{sc}$ (`corootMap`);
  - $\kappa$ restricted along `left` is the image of $s_T$ in the dual
    $\hat T/Z(\hat G)$ of $T_{sc}$, and $\kappa$ restricted along `right` is the image
    of $s_{\bar T}$;
  - $\kappa(m)=1$ for every cocharacter $m$ of $U_K$ with
    $n\,m=\mathrm{right}(\varphi_{sc}\nu)-\mathrm{left}(\nu)$ for some $n\neq0$ and some
    cocharacter $\nu$ of $T_{sc}$.

  The last condition is what ties $s_U$ to LS's construction, and the restrictions
  alone do not imply it. These $m$ are the cocharacters of the subtorus
  $\{\mathrm{left}(t)^{-1}\mathrm{right}(\varphi_{sc}(t))\}\cong T_{sc}/Z_{sc}$ of $U$.
  LS define $s_U$ as the image of $(\tilde s_T,\tilde s_{\bar T})$, where both entries
  come from one element $\tilde s$ of the torus of $\hat G_{sc}$, and $\tilde s_{\bar T}$
  is $\tilde s_T$ transported by $\varphi$. On these cocharacters,
  $s_U(m)=\tilde s_T(\lambda)^{-1}\tilde s_{\bar T}(\varphi\lambda)=1$. Together with
  the restrictions to $T_{sc}$ and $\bar T_{sc}$, this determines $s_U$ on all of
  $X_*(U_K)$. The two restrictions alone fix $s_U$ only up to the finite group dual to
  $Z_{sc}$.
- `IsDeltaIIIOneRelValue … v` says that $v$ is the Tate–Nakayama pairing
  (`HasTorusValue`) of a class `IsRelativeInvariantClass` with an `Aut(K/F)`-fixed
  `IsSUElement`. That is,
  $v=\Delta_{III_1}(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)=
  \langle\mathrm{inv}\binom{\gamma_H,\gamma_G}{\bar\gamma_H,\bar\gamma_G},s_U\rangle$.
  `deltaIIIOneRel` is this value when it exists, and $1$ otherwise.
- `QuasiSplitChoice.imageInG c` is the point $\gamma=f(\delta_H)$ viewed in $G(F)$.
- `deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c` is the product
  $\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$ for the choices `c`, with the terms
  computed in the quasi-split $G$ as in `deltaZero`. These terms depend only on
  $\gamma_H$ and the choices.
- `IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u γH γH' γG γG' c c' left right`
  says the following:
  - `u` realizes `ψ`;
  - $U$ with `left` and `right` is the quotient
    $(T_{sc}\times\bar T_{sc})/\{(z^{-1},z)\}$ (`IsInvariantQuotient`, from
    `Langlands.Endoscopy.TransferFactor.InvariantQuotient`);
  - `c` and `c'` are admissible choices in $G$ (`IsQuasiSplitChoice`) for $\gamma_H$ and
    $\bar\gamma_H$, taken at the points $\gamma$ and $\bar\gamma$ of $G(F)$;
  - $\Delta_{III_1}(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$ has a value. This
    includes that $\psi(\gamma_G)$ and $\psi(\bar\gamma_G)$ are $G_{sc}(K)$-conjugate to
    $\gamma$ and $\bar\gamma$.
- `IsInnerFormRelativeFactorValue … γH γG γH' γG' r` says that, for some admissible
  choices,
  $$r=\frac{(\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV})(\gamma_H,\gamma)}
  {(\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV})(\bar\gamma_H,\bar\gamma)}\cdot
  \Delta_{III_1}(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G).$$
  This is the relative factor $\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$ of
  LS §3.7.

## Remarks

- Take $G'=G$, $\psi=\mathrm{id}$ and $u=1$. Then the cocycle is the image of
  $(\mathrm{inv}(\gamma_H,\gamma_G)^{-1},\mathrm{inv}(\bar\gamma_H,\bar\gamma_G))$, and the
  pairing is $\langle\mathrm{inv}(\gamma_H,\gamma_G),s_T\rangle^{-1}
  \langle\mathrm{inv}(\bar\gamma_H,\bar\gamma_G),s_{\bar T}\rangle$, as noted in LS
  §3.4. No lemma in the module proves this.
- The terms $\Delta_I$, $\Delta_{II}$, $\Delta_{III_2}$ and $\Delta_{IV}$ are computed in
  $G$ at $\gamma$. For $\Delta_{IV}$ this agrees with LS: $\gamma_G$ and $\gamma$ are
  conjugate under $\psi$ followed by conjugation in $G(K)$, so their discriminants
  agree.

## Scope

- $F$ is nonarchimedean, because the Library's Tate–Nakayama duality is.
- The inner-twist property of $\psi$ enters only through `IsInnerTwistCochain`. $\psi$
  is a group isomorphism of $K$-points and is not required to come from an isomorphism
  of group schemes.
- Theorem 3.7.A for inner forms, the existence of admissible choices, and the
  independence of $s_U$ from the witnesses $e,\bar e,e_H,\bar e_H$ are not proved.
  Strong regularity is not imposed.
