# Proof that the projected height image is a full lattice

The theorem `projectedLattice` proves `ProjectedLatticeStatement` from
the module `Langlands.Stabilization.Local.ProjectedLattice`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1, printed p. 935 (PDF p. 375), writes $M(F)^1$ for the
kernel of $H_{\widetilde M}:M(F)\to\mathcal A_{\widetilde M}$ and
$\mathcal A_{\widetilde M,F}$ for its image, the translation group of
the affine space $\widetilde{\mathcal A}_{\widetilde M,F}$. VIII.1.2,
printed pp. 936–937 (PDF pp. 376–377), takes the dual groups
$\mathcal A^\vee_{\widetilde M,F}$ and
$\widetilde{\mathcal A}^\vee_{\widetilde M,F}$ of periods. This treats
$\mathcal A_{\widetilde M,F}$ as a lattice in $\mathcal A_{\widetilde M}$
without further comment. In the proof of VIII.1.3, printed p. 940
(PDF p. 380), the projection of the support of a compactly supported
$f$ to $\widetilde{\mathcal A}_{\widetilde G,F}$ is finite. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The source works in characteristic zero. The Lean statement and this
proof assume only that $F$ is a nonarchimedean local field, together with
the stated coordinate hypotheses.

The Lean proof below follows the coordinates of the statement rather than
the source's wording. Write $q$ for `LocalField.residueCardinality F`,
$c=\log q>0$, $H$ for `projectedHeight M p` and $L$ for its range. The
hypotheses give a family `pair` of continuous linear forms on
$a=$ `Rr.subtorusSpace f`, one for each character fixed by $\theta$.
This family separates points (`sep`), satisfies
$\mathrm{pair}_\chi(p(h))=h(\chi)$ (`ev`), and satisfies `RealizesPairing`.

## Coordinates of the height

By `Endoscopy.localHeight_apply` and
`rationalNormLogarithm_eq_intValuation`, every coordinate of the local
height is an integer multiple of $-c$:

$$
\mathrm{pair}_\chi(H(m)) = \mathrm{localHeight}(m)(\chi)
  = -c\cdot v_\chi(m), \qquad
  v_\chi(m) = \texttt{rationalCharacterValuation}\ M\ m\ \chi\in\mathbb Z.
$$

All equalities in $a$ are proved by applying `sep` and comparing these
coordinates.

## Twist invariance

For a fixed character $\chi$, `Endoscopy.exp_localHeight` identifies
$\exp(\mathrm{localHeight}(m)(\chi))$ with the normalized absolute value
of $\chi(m)$. Since $\chi(\theta m)=\chi(m)$ (the defining property of
`fixedCharacters`) and $\exp$ is injective, the coordinates of
$H(\theta m)$ and $H(m)$ agree.

## The cocharacter formula

Let $\nu$ be a cocharacter of $A$ and $m_\nu=f_M(\nu(\varpi))$, where
$\nu(\varpi)$ is `CocharacterUniformizer.latticeSection F A ν`. By
`Endoscopy.localHeight_restrict`, the $\chi$-coordinate of $H(m_\nu)$
is the local height of $\nu(\varpi)$ on $A$ at the restricted character
`restrictCharacter fM χ.val`. By `rationalNormLogarithm_eq_intValuation`
and `CocharacterUniformizer.rationalCharacterValuation_latticeSection`,
this equals $-c$ times the lattice pairing of the restricted character
with $\nu$. `RealizesPairing` gives the same value of $\mathrm{pair}_\chi$
on $-c\cdot\mathrm{vector}(f\circ\nu)$. Separation gives
$H(m_\nu)=-c\cdot\mathrm{vector}(f\circ\nu)$.

## Discreteness

The private lemma `discrete_of_coordinates` works in a finite-dimensional
real normed space $V$, with a separating family $b_i$ of continuous
linear forms and a subgroup $L$ on which every $b_i$ takes values in
$-c\,\mathbb Z$. The open sets $\{b_i\ne0\}$ cover the unit sphere, since
a point where all $b_i$ vanish is $0$. Compactness of the sphere selects
finitely many indices. Near $0$ in $L$, these finitely many coordinates
have absolute value less than $c$, so they vanish. If such an $x$ were
nonzero, $x/\lVert x\rVert$ would lie on the sphere with all selected
coordinates zero, which contradicts the cover. Hence $\{0\}$ is open in
$L$, and $L$ is discrete. The coordinate computation above supplies the
hypothesis on $L=H(M(F))$.

## Full rank

`Rr.subtorusSpace f` is by definition the real span of the vectors
$\mathrm{vector}(f\circ\nu)$. Each of them is $(-c)^{-1}H(m_\nu)$ by
the cocharacter formula, so it lies in the real span of $L$. Hence $L$
spans $a$. The private lemma `full_of_span` regards $L$ as a
$\mathbb Z$-submodule. Discreteness and spanning make it an `IsZLattice`.
It takes the finite $\mathbb Z$-basis `Module.finBasis ℤ` and turns it
into a real basis of $a$ with `Module.Basis.ofZLatticeBasis`. By
`Module.Basis.ofZLatticeBasis_span`, the integral span of that basis is
$L$, which is `Spectral.FullLattice L`.

## Local constancy and finite images of compact sets

The private lemma `constant_projected` works with the topology
`rationalPointTopology` on $M(F)$, which makes it a topological group
(`rationalPoint_isTopologicalGroup`). There the common norm kernel
`rationalCommonNormKernel M` is open (`isOpen_rationalCommonNormKernel`),
and by `rationalNormLogarithm_ker` it is the kernel of
`rationalNormLogarithm`. For $n$ near $m$, $m^{-1}n$ lies in this kernel.
Then $n$ and $m$ have the same norm logarithm, hence the same local height
and the same value of $H$. For a compact $K\subseteq M(F)$, the restriction
of $m\mapsto H(m)$ to $K$ is locally constant on a compact space. It
therefore has finite range (`IsLocallyConstant.range_finite`), and this
range is the image of $K$.
