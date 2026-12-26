# Restricting the logarithmic class spaces along a Levi inclusion

The theorem `leviGerm` proves `LeviGermStatement` at arbitrary universe
levels `u` (the Euclidean ambient space `E`) and `v` (the local field `F`).
It constructs the two restriction maps `Q` and `R` and computes the images of
the class spaces, for integral roots and for roots with a common
denominator.

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
section II.3.10 ("Termes $\rho_J$ et induction"), printed pp. 296–299.

* Printed p. 297: for $\tilde L\in\mathcal L(\tilde R)$ with
  $\mathcal A^{\tilde G}_{\tilde R}=\mathcal A^{\tilde M}_{\tilde R}
  \oplus\mathcal A^{\tilde L}_{\tilde R}$ (condition (1)), the injection
  $A_{\tilde M}\to A_{\tilde R}$ gives an injection
  $\Sigma^L(A_{\tilde R})\to\Sigma^G(A_{\tilde M})$ and an injection
  $\mathcal J^{\tilde L}_{\tilde R}\to\mathcal J^{\tilde G}_{\tilde M}$.
  To $J\in\mathcal J^{\tilde L}_{\tilde R}$ are attached two spaces $U_J$,
  of germs on $A_{\tilde R}(F)$ and on $A_{\tilde M}(F)$, and the second
  is the set of restrictions of the elements of the first.
* Printed p. 299: $u_{\underline\alpha}(a)=u_{\underline\beta}(a)$ for every
  $\underline\beta\in J'_{\underline\alpha}$, that is, a logarithmic product
  for lower roots restricts to the product for their restrictions; and the
  Variante at the end of the section, for a system of functions $B$, where
  the roots are replaced by rational multiples. With numerators over one
  denominator $N$ this is the part of the statement about `R`.
* The spaces $U_J$ are defined in II.3.1, printed p. 276, as the spans of
  the germs at $1$, of functions defined almost everywhere on
  $A_{\tilde M}(F)$, of the products
  $a\mapsto\prod_i\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$ for the families
  $\{\alpha_i\}$ in $J$.

## Normalization

* Split coordinates. $A_{\tilde R}(F)$ is `Torus F K` $=(F^\times)^K$ and
  $A_{\tilde M}(F)$ is `Torus F I`. A character is an integer vector, and
  `eval α a` $=\prod_k a_k^{\alpha_k}$. The inclusion
  $A_{\tilde M}\to A_{\tilde R}$ is the homomorphism `torusMap D.M`, whose
  coordinate `k` is the character `D.M k` of $A_{\tilde M}$. Restriction of
  characters is $r=$ `integralPull D.M`, and
  `eval_torusMap` gives `eval β (torusMap D.M a) = eval (r β) a`.
* Roots and classes. `D.levis` consists of the spaces
  `liftLevi D.aR D.b B`, for subsets `B` of `D.S`, with nonzero descent
  coefficient $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$, that is
  condition (1). For such `L`, $S=$ `D.lower L` is the set of roots of
  `D.S` whose coroot `D.b β` is orthogonal to `L`, the roots
  $\Sigma^L(A_{\tilde R})$. $T=r(S)$ is `imageRoots L`, and `D.T` is the
  upper root set $\Sigma^G(A_{\tilde M})$. Both sides use the rank
  `D.n` $=\dim\mathcal A^{\tilde G}_{\tilde M}$. A class is the integral
  span of `D.n` roots linearly independent over $\mathbb R$, and the
  injection of classes is $J\mapsto$ `J.map r`.
* Logarithms. `monomial α a` is
  $\prod_i\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$, with the
  residue-normalized absolute value ($|\varpi|_F=q^{-1}$) and the real
  logarithm totalized by $\log 0=0$ on the root walls. `logSpan F S` is the
  complex span of the constant $1$ and of the products of permitted lists
  of positive length in $S$.
* Germs. `atOne F I` is the filter $\mathcal N(1)\sqcap\mathrm{ae}$ for a
  Haar measure on `Torus F I`. Only its null sets matter, so the choice of
  Haar measure is irrelevant. `germ F I` sends a total function to its
  germ, and `U F S n J` is the image under `germ` of the span of the
  products of permitted lists with lattice `J`.
* Common denominator. For $N>0$, roots and lattices are numerators
  $m=N\alpha$. `rationalLog F N m t` is
  $\log|\varepsilon-\varepsilon^{-1}|_F$ with
  $\varepsilon=$ `rationalEval F (m/N) t` $=\exp\langle m/N,\log t\rangle$,
  computed through the exponential chart of $F$. `rationalU` and
  `rationalClassSum` are formed with these factors, and the weights `b` of
  a class sum are arbitrary real functions on bases.
* The maps `Q` and `R` are defined on the whole germ spaces, but only their
  values on `germ` of `logSpan F S` (for `Q`) and on the germs of the
  rational class sums (for `R`) are prescribed. Outside these subspaces they
  are not canonical.

## The proof

The difficulty is that $A_{\tilde M}(F)$ may be a Haar-null subset of
$A_{\tilde R}(F)$, so precomposition with `torusMap D.M` is not defined on
almost everywhere germs. The proof shows that on the logarithmic span a
representative with zero germ restricts to a function with zero germ.

**Generic vanishing (`generic_zero`).** Let `f` lie in `logSpan F S` on
`Torus F K` with `germ F K f = 0`. Then `f` vanishes on `U ∩ V` with `U` a
neighborhood of $1$ and `V` of full measure. Near $1$ no character of `S`
takes the value $-1$, since $1\neq-1$ in characteristic zero. At a point
where the characters of `S` avoid $\pm1$, each factor
$\log|\chi-\chi^{-1}|_F$ is continuous, because $\chi-\chi^{-1}\neq 0$
there. So `f` is continuous at such a point (private lemma `cont_logs`). Near
$1$, `U` is a neighborhood of each point `a`. If `f a ≠ 0` at such a point
off the walls, then `f` is nonzero on a neighborhood of `a` contained in
`U`, so this neighborhood misses `V`. Its positive Haar measure
contradicts the fullness of `V`. Hence `f` vanishes near $1$
at every point off the root walls of `S`, which is `GenericEq S f 0`.

**From generic vanishing to the germ (`zero_of_generic`).** Let `f` lie in
`logSpan F S` on `Torus F I` with $0\notin S$ and `GenericEq S f 0`. Take
the radius `coordinateRadius`, a radius by the first part of
`radialUniqueness`. On an admissible domain
$c\,d(a)<|\alpha(a)-1|_F$ ($c>0$) no character of `S` equals $1$, so
`f a = 0` there and `f` satisfies every power bound. So `f` is equivalent
to $0$, and `germUniqueness`, which is II.3.1(2), gives `germ F I f = 0`.

**Restriction on the logarithmic span.** `restrict_monomial` is the
identity `monomial β ∘ torusMap D.M = monomial (r ∘ β)`, by
`eval_torusMap`. This is $u_{\underline\alpha}(a)=u_{\underline\beta}(a)$
of p. 299. By `permitted` (module `LeviRootRestrictionProof`) restriction
preserves real independence of lower roots, so a permitted list of `S`
goes to a permitted list of `imageRoots L` (`restrict_permitted`), and
`restrict_logs` follows by induction on the span. Zero is not an image
root, because `r` is injective on the integral span of `S`
(`inj_lattice`) and $0\notin$ `D.S`. Now let `f` lie in the logarithmic
span with zero germ. By `generic_zero`, pulled back along the continuous
map `torusMap D.M`, `f ∘ torusMap D.M` vanishes near $1$ at the points
where no image root equals $1$. Indeed at such a point `eval β` of the
image is `eval (r β)`, which is not $1$. `zero_of_generic` then gives
`restrict_zero`. In `exists_restrict`, put
`V = logSpan F S`, `f = germ F K` on `V` and `g` the germ of the
restriction on `V`. The kernel inclusion `ker f ≤ ker g` is
`restrict_zero`. So `g` factors through `V / ker f`, which is isomorphic
to the range of `f`. This gives a linear map on a subspace of the germ
space of `Torus F K`, and `LinearMap.exists_extend` extends it to `Q`.

**Images of the class spaces (`restrict_U`).** `representatives_logs`
places the representatives of every class space in the logarithmic span:
a list of length $0$ gives the constant $1$, a longer list a product. So
`Q` acts on the generators of `U F S D.n J` by `restrict_monomial`. A
generator for a permitted list `β` with lattice `J` goes to the generator
for `r ∘ β`, which is permitted for `imageRoots L` with lattice `J.map r`.
Conversely let `α` be permitted for `imageRoots L` with lattice
`J.map r`, where `J ∈ classes S D.n`. Choose lower roots `β i` with
`r (β i) = α i` (`lift_permitted`). The list `β` is independent over
$\mathbb R$ because `pullReal D.M ∘ β` is the independent list `α`. Its
lattice and `J` are classes of `S` with image `J.map r`. By `above_card`
there is at most one such class, so `lattice β = J`. The two inclusions of
spanning sets give `(U F S D.n J).map Q = U F T D.n (J.map r)`.

**Common denominator.** `rationalSpaceLaws` gives linear equivalences
`eK` and `eI` of the germ spaces with `e (germ f) = germ (t ↦ f (t ^ N))`.
They carry `rationalU F N S n J` onto `U F S n J` and the germ of a
rational class sum to the germ of the class sum with the same weights. Put
`R = eI⁻¹ ∘ Q ∘ eK`. For the formula on a class sum, `eK` turns it into
the integral class sum, which lies in the logarithmic span (`classSum_mem`
and `representatives_logs`). So `Q` sends it to the germ of its
restriction. After applying `eI`, it remains to compare two germs on
`Torus F I`. By `powerChart`, near $1$
`rationalEval F (m/N) (s ^ N) = eval m s` for each numerator `m`. Since
`torusMap D.M` is a continuous homomorphism, it commutes with the `N`th
power map and sends a neighborhood of $1$ into one. Hence each rational
factor of the restricted rational class sum, evaluated at `t ^ N`, equals
the corresponding integral factor of the restricted class sum at `t`,
near $1$ (private lemma `scaled_sum`). Equality on a neighborhood of $1$
gives equality of germs. For the images,
`eI ∘ R = Q ∘ eK` and the two transports of `rationalSpaceLaws` reduce
`(rationalU F N S D.n J).map R = rationalU F N T D.n (J.map r)`, after
applying the injective map induced by `eI` on submodules, to the integral
equality.

**Inclusion into the upper spaces.** By `root_mem` every image root lies
in `D.T`, so `T ⊆ D.T`. Every permitted list for `T` is permitted for
`D.T` with the same lattice. This gives `U F T D.n (J.map r) ≤
U F D.T D.n (J.map r)` by monotonicity of spans, and the rational
inclusion is `rationalU_mono`. Equality with the upper space is not
claimed.

## Dependencies

`inj_lattice`, `permitted`, `above_card` and `root_mem` come from the
module `LeviRootRestrictionProof`; `germUniqueness` from `RigidityProof`;
`radialUniqueness` from `Langlands.Endoscopy.Weighted.LogGermRigidityProof`;
`powerChart` from `PowerChartProof`; `rationalSpaceLaws` from
`RationalSpaceLawsProof`; `classSum_mem` from `BasisSumLawsProof`;
`mem_classes` from `LatticeLawsProof`; and `rationalU_mono` from
`RationalRhoLawsProof`.
