# Affine points of the fixed group over an affine base

The module `Langlands/Ngo/Hitchin/FixedCharacters.lean` describes the
$T$-points of the fixed group
$J^\flat = $ `Q.fixedGroup (E.inducedAction σ D b ρ)` over a test scheme $T$
as characters $\chi : M \to \Gamma(T\times_Y Z,\mathcal O)^\times$ of the
dual lattice that are equivariant for the contragredient action of $G$
(`fixedCharacters`). This module specializes that description to an affine
base $\operatorname{Spec} R \to Y$ over which the cover $p : Z \to Y$ becomes
$\operatorname{Spec} B$. There the algebra points of the base change of
$J^\flat$ are the fixed Weil points `FixedWeil.points` of
`Langlands/GroupScheme/FixedWeil.lean`, naturally in the algebra. This is the
form in which $J^\flat$, the finite type Néron model of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.8.1, restricted to a completed
disc, can be compared with the local fixed Weil functors.

## Transport of equivariant characters

For a commutative group $N_1$ with endomorphisms $b_1(k)$, a commutative group
$N_2$ with endomorphisms $b_2(k)$ ($k \in K$) and an isomorphism
$f : N_1 \cong N_2$ with $f(b_1(k) y) = b_2(k) f(y)$,
`fixedHomsCongr τ f hf` is the multiplicative equivalence
$\chi \mapsto f\circ\chi$ between the groups
`FixedWeil.Induction.fixedHoms τ b₁` and `FixedWeil.Induction.fixedHoms τ b₂`
of equivariant characters (`fixedHomsCongr_apply`).

## The pulled back cover over an algebra

Fix a pullback square `h : IsPullback q (Spec.map (algebraMap R B)) p b₀`
with $q : \operatorname{Spec} B \to Z$ and $b_0 : \operatorname{Spec} R \to Y$.
For an $R$-algebra $A$, `algebraTest b₀ A` is $\operatorname{Spec} A$ viewed
over $Y$ through $b_0$.

- `isPullback_tensor h A` pastes the pushout square of
  $R \to A,\ R \to B \to B\otimes_R A$ (`CommRingCat.isPushout_tensorProduct`,
  turned into a pullback of spectra by `isPullback_SpecMap_of_isPushout`)
  with `h`: the scheme $\operatorname{Spec}(B\otimes_R A)$ is the pullback of
  $p$ along $\operatorname{Spec} A \to Y$.
- `tensorIso h A` is the resulting isomorphism from
  $\operatorname{Spec}(B\otimes_R A)$ to the pulled back cover
  `((Over.pullback p).obj (algebraTest b₀ A)).left`. Its projections are
  computed by `tensorIso_hom_fst` and `tensorIso_hom_snd`.
- `tensorSections h A` is the ring isomorphism from the global functions on the
  pulled back cover to $B\otimes_R A$: pullback along `tensorIso h A`
  followed by `Scheme.ΓSpecIso` (`tensorSections_apply`).
- `ΓSpecIso_appTop` states that pulling back global functions along
  $\operatorname{Spec}\varphi$ is $\varphi$ under `Scheme.ΓSpecIso`, and
  `tensorSections_comp` deduces that a map $k$ of pulled back covers that
  `tensorIso` carries to $\operatorname{Spec}\varphi$ acts on global
  functions through $\varphi$.

Let $\sigma : G \to \operatorname{Aut}(Z/Y)$ be an action and
$\rho_B : G \to \operatorname{Aut}_R(B)$ an action by $R$-algebra maps with
$\operatorname{Spec}(\rho_B(g)) \circ q = q\circ\sigma(g^{-1})$ (hypothesis
`hρ`).

- `tensorIso_deck` states that `tensorIso` carries the deck transformation
  `UnitRestriction.deckTest` of $\sigma(g^{-1})$ on the pulled back cover to
  the spectrum of `FixedWeil.act ρB A g`, which is
  $\rho_B(g)\otimes\mathrm{id}_A$. Consequently `tensorSections_deck`
  states that pulling back global functions along that deck transformation is
  $\rho_B(g)\otimes\mathrm{id}_A$ on $B\otimes_R A$.
- `tensorIso_natural` and `tensorSections_natural` state the same for the map
  of pulled back covers induced by an $R$-algebra map $f : A \to C$, which
  corresponds to $\mathrm{id}_B\otimes f$
  (`Algebra.TensorProduct.lTensor`).

Each identity of scheme maps is checked on the two pullback projections
(`pullback.hom_ext`), where both sides are spectra of ring maps.

## The fixed group

Let $E$, $D$, $b$, $e$, $\rho$ and $Q$ be as in `fixedCharacters`, and let
`affineFixedGroup b₀ σ E D b ρ Q` be the base change of the fixed group
`Q.fixedGroup (E.inducedAction σ D b ρ)` along $b_0$, a group scheme over
$\operatorname{Spec} R$. Write $M$ for the dual lattice with the
contragredient representation `contragredient e ρ`.

- `points_eq_fixedHoms` states that `FixedWeil.points ρB (contragredient e ρ) A`
  is the subgroup `FixedWeil.Induction.fixedHoms` of characters
  $\chi : M \to (B\otimes_R A)^\times$ with
  $\chi(\rho(g^{-1})^{t} m) = (\rho_B(g)\otimes\mathrm{id}_A)(\chi(m))$.
- `affineFixedPoints h σ ρB hρ E D b e ρ Q A` is a multiplicative equivalence
  from the $A$-points of `affineFixedGroup b₀ σ E D b ρ Q` to
  `FixedWeil.points ρB (contragredient e ρ) A`. It composes the base change
  adjunction on points (`baseChangePointsEquiv`), `fixedCharacters` for the
  test `algebraTest b₀ A`, the transport `fixedHomsCongr` along the units of
  `tensorSections h A` (equivariant by `tensorSections_deck`) and
  `points_eq_fixedHoms`. `affineFixedPoints_apply` states that the character
  of a point $x$ is the character `characterPoints` of the adjoint point of
  $x$ in $K$, read in $B\otimes_R A$ through `tensorSections`.
- `affineFixedPoints_natural` states that `affineFixedPoints` commutes with
  extension of coefficients along $f : A \to C$, using
  `baseChangePointsEquiv_naturality`, `characterPoints_natural` and
  `tensorSections_natural`.
- `affineFixedPointIso` packages these as a natural isomorphism of
  group-valued functors on $R$-algebras
  $$
  \texttt{affinePointFunctor}\,(\texttt{affineFixedGroup}\ b_0\ \sigma\ E\ D\ b\ \rho\ Q)
  \cong \texttt{FixedWeil.pointFunctor}\ \rho_B\ (\texttt{contragredient}\ e\ \rho).
  $$

Thus over an affine base the base changed fixed group represents the fixed
points of the Weil restriction along $R \to B$ of the split torus with
character lattice $M$, for the diagonal action of $G$ on $B$ and on $M$.
