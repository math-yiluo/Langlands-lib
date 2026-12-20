# Rational character heights identify the fixed real Levi flat

This module proves `Langlands.Endoscopy.Weighted.leviHeightStatement`, a proof of
`LeviHeightStatement` from `Langlands.Endoscopy.Weighted.LeviHeight`. The statement
encodes, in the lattice coordinates of `PairedWeightSpaces`, the identification
$\mathfrak a_{M}=\operatorname{Hom}_{\mathbb Z}(X^*_F(M),\mathbb R)$ used for local heights
in Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1, p. 150. The proof below follows the standard argument through
the split component and the largest split subtorus of a maximal torus; it is written
directly for the objects of the Library.

## Setting

$M$ is a connected reductive group over a non-archimedean local field $F$, with separable
closure $K = F^{\mathrm{sep}}$. `P : GaloisPinningData F K M` gives a torus `P.torus` over
$F$ with inclusion `P.inclusion` into $M$, split over $K$ and a maximal torus there, with a
split pinning of $M_K$. `L : LeviCoordinates` identifies the characters of `P.torus` over
$K$ with $D.X$ (`L.weight`) and the roots with the indices in $S$. The hypothesis `hGal`
says that the Galois action on characters becomes the action $\rho(\pi(\sigma))$ in these
coordinates. Write $\varphi = e(v)$ for $v \in$ `fixedFlat e ρ S`: a $\mathbb Q$-linear
map $D.X_{\mathbb Q} \to \mathbb R$ vanishing on the roots indexed by $S$ and invariant
under $\rho(\Gamma)$. Composition is written in diagrammatic order, as in Lean:
$g \gg h$ is $g$ followed by $h$.

## Auxiliary results

- `eq_zero_of_ratMap`: a $\mathbb Q$-linear map on $\mathbb Q \otimes_{\mathbb Z} X$
  vanishing on all $1 \otimes x$ is zero.
- `weight_restrict`: `L.weight (LeviHeight.restrict P L χ)` is the base change of the
  restriction of $\chi$ to `P.torus`.
- `galoisAction_weightEquiv`, `weight_rho`: the Galois action of the root datum is the
  Galois representation `characterLattice.galoisRepresentation` on characters of
  `P.torus`, so by `hGal` the weights of $\rho(\pi(\sigma))x$ and the Galois translate of
  the weight of $x$ agree.
- `isTorus_torus`: `P.torus` is a torus over $F$.

## Surjectivity: `eval_surjective`

Let $a : A \to M$ be a split component, $f : A \to$ `P.torus` with
$f \gg$ `P.inclusion` $= a$, and suppose restriction of rational characters along $a$
is injective. Given a real height $y$ on $X^*_F(M)$, extend it to $y'$ on $X^*(A)$
(`Module.Baer.of_divisible`: $\mathbb R$ is divisible, hence injective as a
$\mathbb Z$-module). Define $\psi_0(x) = y'(\text{the character of } A \text{ whose base
change is } f_K \gg$ `L.weight x`$)$ and extend it $\mathbb Q$-linearly to $\varphi$
(`LinearMap.liftBaseChange`).

- $\varphi$ kills the roots of $S$: $f_K \gg$ `P.inclusion` is the base change of the
  central map $a$, so `root_restrict_eq_zero_of_isCentral` kills every root restricted
  to $A_K$.
- $\varphi$ is $\rho(\Gamma)$-invariant: by `weight_rho`, Galois naturality
  (`characterLattice.galoisRepresentation_naturality`), and Galois invariance of the
  base change of characters of $A$ (`characterLattice.galoisRepresentation_baseChange`),
  using surjectivity of $\pi$.
- On restricted rational characters $\varphi$ returns $y$, since restriction along $a$
  is restriction along `P.inclusion` followed by $f$.

## Injectivity: `eval_injective`

Let $s : S_0 \to$ `P.torus` be the largest split subtorus (`IsLargestSplitSubtorus`),
and $r : D.X \to X^*(S_{0,K})$, $r(x) = s_K \gg$ `L.weight x`.

1. `eq_zero_of_restrict_eq_zero`: if $r(z) = 0$ then $\varphi(1 \otimes z) = 0$. The sum
   $\bar z = \sum_{g \in \Gamma} \rho(g) z$ has a Galois-fixed weight (by `weight_rho`
   and reindexing by left multiplication), and its restriction to $S_{0,K}$ is zero (by
   Galois naturality of restriction along $s$). By
   `IsLargestSplitSubtorus.galoisFixed_character_eq_zero` its weight is zero, so
   $\bar z = 0$. Invariance gives $\varphi(1 \otimes \bar z) = |\Gamma| \varphi(1 \otimes z)$.
2. `isCentral_of_pairing_root`: a cocharacter $\nu$ of $S_0$ whose base change pairs
   to zero with all $s_K \gg \alpha$ for roots $\alpha$ makes $\nu \gg s \gg$
   `P.inclusion` central. Over $K$ this is `rootAnnihilatorCentrality` (with the roots of
   `P.inclusion` over $K$ equal to the roots of the split pinning); centrality descends
   to $F$ by `IsCentral.of_faithful_baseChange`.
3. `cocharacter_eq_zero`: if moreover $\nu$ pairs to zero with $s \gg \chi|_{T}$ for
   every rational character $\chi$, then $\nu = 0$. The central cocharacter factors as
   $h \gg a$ through the split component (`IsSplitComponent.exists_comp_eq_of_isCentral`),
   and $h \gg f = \nu \gg s$ because `P.inclusion` is a closed immersion
   (`cancel_closedSubgroup`, a closed subgroup is a monomorphism). Then $h$ pairs to zero
   with the restrictions of all rational characters, a subgroup of finite index of
   $X^*(A)$ (`AddSubgroup.nsmul_index_mem`), hence with all of $X^*(A)$, so $h = 0$
   (`FixedSubtorusReflection.cocharacter_ext`). Thus $\nu \gg s = 0$, and $\nu = 0$
   since $s$ is a closed immersion.
4. Let $G$ be a finite generating set of $X^*_F(M)$ and
   $R_0 = \{\text{roots of } S\} \cup$ `LeviHeight.restrict` $(G)$. A cocharacter of
   $S_{0,K}$ orthogonal to $r(R_0)$ is the base change of a cocharacter $\nu$ of $S_0$
   (`IsSplitTorus.cocharacterLattice_baseChange_bijective`), to which steps 2 and 3
   apply (orthogonality to all rational characters follows from orthogonality on $G$
   by `LinearMap.ext_on`, using `latticePairing_baseChange` and `weight_restrict`).
   By `IsSplitTorus.toRat_mem_ratSpan_iff_annihilator`, $1 \otimes r(x)$ lies in the
   rational span of $r(R_0)$ for every $x \in D.X$. Hence
   $1 \otimes x \in \operatorname{span}_{\mathbb Q}(R_0) + \ker(\mathbb Q \otimes r)$.
5. Since $\mathbb Q$ is flat over $\mathbb Z$ (`IsLocalization.flat`),
   $\ker(\mathbb Q \otimes r)$ is spanned by $\mathbb Q \otimes \ker r$
   (`Module.Flat.ker_lTensor_eq`), on which $\varphi$ vanishes by step 1. $\varphi$
   vanishes on the roots of $S$ (definition of `fixedFlat`) and on restricted rational
   characters (the hypothesis $\mathrm{eval}(v) = 0$). So $\varphi = 0$ by
   `eq_zero_of_ratMap`, and $v = 0$.

## Final assembly: `leviHeightStatement`

From `IsConnectedReductive M`: a split component $a : A \to M$
(`splitComponentStatement`), injectivity and finite index of restriction of rational
characters (`characterRestriction`), and finite generation of $X^*_F(M)$
(`rationalCharacterLattice`). `P.inclusion` is a closed subgroup and a maximal torus over
$F$ (`IsClosedSubgroup.of_baseChange_of_isAffine`, `IsMaximalTorus.of_baseChange`, using
that $\operatorname{Spec} K \to \operatorname{Spec} F$ is fpqc). The central torus $A$
factors through it (`IsCentral.exists_factor_of_isMaximalTorus`), and `P.torus` has a
largest split subtorus (`exists_largestSplitSubtorus`). Surjectivity of the unramified
quotient map is `π.surj`; the two halves above give bijectivity.
