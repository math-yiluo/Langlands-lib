# Orthogonality of the extended form on the connected centralizer

`centralizerOrthogonality` proves `CentralizerOrthogonalityStatement`
of [CentralizerArrangementInputs](CentralizerArrangementInputs.md)
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, p. 143). Let $Q$ be a real function on the cocharacters of $G$
that is invariant under conjugation by $G(F)$ and under $\delta$, and whose
restriction to every split torus $S \hookrightarrow G$ is the diagonal of a
positive definite symmetric bilinear form on $\mathbb R \otimes X_*(S)$. Let $A_R$ be the torus
of `L₀`, with $\varphi\colon A_R \to M$ its map to $M$ through the Levi $R$ of
the connected centralizer, and let $A_{\tilde M}$ be the torus of `L'`, with
$g\colon A_{\tilde M} \to A_R$ compatible with the maps to $M$. If a
cocharacter $\nu$ of $A_R$ is killed by the restrictions through $\varphi$ of
all $\theta$-fixed rational characters of $M$, then for every cocharacter
$\nu'$ of $A_{\tilde M}$,
$$Q(\nu + g\nu') = Q(\nu) + Q(g\nu')$$
for the cocharacters of $G$ obtained through $\varphi$ and $m\colon M \to G$.

## Linear-algebra and cancellation lemmas

The namespace `CentralizerOrthogonality` contains the auxiliary results.

- `tmul_eq_smul_one_tmul`: $r \otimes a = r\,(1 \otimes a)$ in
  $\mathbb R \otimes_{\mathbb Z} X$.
- `bilinForm_eq_of_diag`: two symmetric real bilinear forms on
  $\mathbb R \otimes_{\mathbb Z} X$ with the same values on all
  $(1 \otimes a, 1 \otimes a)$ are equal (polarization, then extension from
  pure tensors).
- `eq_zero_of_fixed_of_mem_span_negated_real`: for a finite group $W$ acting
  $\mathbb R$-linearly on $E$, a $W$-fixed vector in the span of vectors each
  negated by some element of $W$ is zero. This is the real-coefficient form of
  `Langlands.LinearAlgebra.eq_zero_of_fixed_of_mem_span_negated` (stated
  there over $\mathbb Q$), proved the same way: the sum
  $\Sigma = \sum_w \rho(w)$ satisfies $\Sigma\rho(s) = \Sigma$, so it kills
  every spanning vector $r$ (as $\Sigma(-r) = \Sigma(r)$), while
  $\Sigma x = |W|\,x$ for the fixed vector $x$.
- `cancel_of_mono`, `groupHom_cancel`: homomorphisms of group schemes that
  agree after a monomorphism are equal; the second is the version for
  homomorphisms of commutative group schemes, read as homomorphisms of group
  schemes by `CommGroupScheme.groupHom`.
- `bilinForm_aut_invariant`: if $\beta$ is symmetric with
  $\beta(1\otimes a, 1\otimes a) = q(a)$ for every cocharacter $a$ of a torus
  $T$, and an automorphism $\sigma$ of $T$ preserves $q$, then the induced
  real action of $\sigma$ on $\mathbb R \otimes X_*(T)$ preserves $\beta$
  (by `bilinForm_eq_of_diag`).
- `characterRealAut_eq_self`: on a split torus the pairing between
  $\mathbb R \otimes X^*(T)$ and $\mathbb R \otimes X_*(T)$ is perfect
  (`RealTorusSpace.isPerfPair_of_isSplitTorus`). If $y$ represents
  $\beta(\cdot, 1 \otimes \mu)$ under it, and $\sigma$ preserves $\beta$ and
  fixes $\mu$, then $\sigma$ fixes $y$.
- `mem_range_restrict`: let $T \to M$ be a maximal split torus of a connected
  reductive group. A vector of $\mathbb R \otimes X^*(T)$ fixed by every
  element of the normalizer of $T$ lies in the image of
  $\mathbb R \otimes X^*(M)$ under restriction. By
  `relativeCharacterRootComplement` the span of the relative roots and this
  image are complementary. The image is stable under the relative Weyl group
  (`relativeWeylFullRealAction_restrictionRange`), so the root-span component
  of the vector is also Weyl-fixed. Every relative root is negated by some
  Weyl element (`IsConnectedReductive.exists_weylAction_eq_neg`) and the Weyl
  group is finite (`IsConnectedReductive.finite_relativeWeylGroup`), so that
  component vanishes.

## Orthogonality on a maximal split torus

`orthogonal_of_fixedCharacters` is the core step. Let $i_T\colon T \to M$ be
a maximal split torus of the connected reductive group $M$, let
$m\colon M \to G$ be a monomorphism, and let $\delta$ on $G$ restrict to the
automorphism $\delta_M$ of $M$. Let $\beta$ be a symmetric form on
$\mathbb R \otimes X_*(T)$ with $\beta(1\otimes a, 1\otimes a) = Q(m\,i_T\,a)$.
Let $\mu$ be a cocharacter of $T$ whose image in $M$ is central and fixed by
$\delta_M$. Let $\nu \in \mathbb R \otimes X_*(T)$ be killed by the
restriction to $T$ of every $\delta_M$-fixed rational character of $M$. Then
$\beta(\nu, 1 \otimes \mu) = 0$.

1. Since $Q$ is invariant under conjugation by $G(F)$ and $m$ intertwines
   inner automorphisms (`innerIso_hom_comp`), the values of $Q$ through $m$
   are invariant under conjugation by $M(F)$. Since $m\delta = \delta_M m$,
   they are also invariant under $\delta_M$.
2. Let $y \in \mathbb R \otimes X^*(T)$ represent $\beta(\cdot, 1\otimes\mu)$
   under the perfect pairing. An element $n$ of the normalizer of $T$ in
   $M(F)$ acts on $T$ by `normalizingAut`. That automorphism preserves the
   values of $Q$, hence $\beta$, and it fixes $\mu$ because $\mu$ is central.
   So $y$ is fixed by $n$ (`characterRealAut_eq_self`), and
   `mem_range_restrict` gives $y = \operatorname{res}(c)$ with
   $c \in \mathbb R \otimes X^*(M)$.
3. The torus $T$ composed with $\delta_M$ is again a maximal split torus, so
   by `smoothMaximalSplitTorusConjugacy` there are $g_0 \in M(F)$ and an
   automorphism $e$ of $T$ with $\operatorname{Int}(g_0) \circ i_T =
   \delta_M \circ i_T \circ e$. The automorphism $e$ preserves the values
   of $Q$ (step 1) and fixes $\mu$ (central and $\delta_M$-fixed), so it fixes
   $y$.
4. Rational characters are invariant under inner automorphisms
   (`rationalCharacters.comp_innerIso_hom`). Hence restricting $\delta_M^*c$
   to $T$ gives the image of $\operatorname{res}(c)$ under $e$, which is
   $\operatorname{res}(c)$ by step 3. Restriction
   $X^*(M) \to X^*(T)$ is injective
   (`WallCharacterSum.characterRestrict_injective`) and $\mathbb R$ is flat
   over $\mathbb Z$, so the real restriction is injective, and
   $\delta_M^* c = c$.
5. Tensoring with the flat $\mathbb Z$-module $\mathbb R$ preserves the
   exact sequence $0 \to \ker(\delta_M^* - 1) \to X^*(M) \to X^*(M)$, so $c$
   lies in the image of $\mathbb R \otimes \ker(\delta_M^* - 1)$. By the
   hypothesis on $\nu$ every pure tensor there pairs to zero with $\nu$, so
   $\beta(\nu, 1\otimes\mu) = \langle \operatorname{res}(c), \nu\rangle = 0$.

## The proof of the statement

1. $M$ is connected reductive, since it is isomorphic (`T.levi.genericIso`)
   to the generic fibre of the reductive model `T.redM`
   (`IsReductive.isConnectedReductive_algebraMap`), and
   $m$ is a monomorphism (`L'.centralizer`).
2. The image of $\varphi$ is a split subtorus $E$ of $M$
   (`IsSplitTorus.nonempty_fppfImage`). It extends to a maximal split torus
   $i_S\colon S \to M$ (`exists_maximalSplitTorus_extension`). This gives
   $p\colon A_R \to S$ with $i_S \circ p = \varphi$.
3. The hypothesis on $Q$ applied to $m \circ i_S$ gives a symmetric form
   $\beta$ on $\mathbb R \otimes X_*(S)$ with
   $Q(m\,i_S\,a) = \beta(1\otimes a, 1\otimes a)$. Thus the three values of
   $Q$ in the claim are $\beta$ evaluated on the diagonal at $p\nu + p g\nu'$,
   at $p\nu$ and at $p g\nu'$. Expanding by bilinearity and symmetry, the claim
   is $\beta(1\otimes p\nu, 1\otimes p g\nu') = 0$.
4. The image of $\mu = p g \nu'$ in $M$ is that of $\nu'$ through `L'.fM`
   (compatibility of $g$). It is central in $M$: every point of $M(F)$ lies in
   the centralizer of the torus of `L'` (`L'.centralizer`,
   `mem_torusCentralizer_base_iff`). It is fixed by $\delta_M$ (`L'.fixed`,
   `T.preserves`).
5. If $\chi$ is a $\delta_M$-fixed character of $M$, then it is fixed by
   `T.leviAction`, so it is a $\theta$-fixed character. Its restriction to $S$
   pairs with $p\nu$ as its restriction through $\varphi$ pairs with $\nu$,
   which is zero by hypothesis.
6. `orthogonal_of_fixedCharacters` applied to $S$, $\mu$ and $1\otimes p\nu$
   gives the required vanishing.
