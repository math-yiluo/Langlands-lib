# Transfer of semi-global weighted characters

`SemiGlobalTransferStatement` gives the proposition and the remark of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.8, p. 1200. Fix the elliptic relevant datum of $\tilde M$, the global
height $X$ and a finite set of places as in X.4.6. In finite coordinates
$z\in\mathfrak a_{\tilde M,\mathbb C}^*$, let $S$ be the common locus
where the component evaluations are defined. For a stable representation
$\pi'_V$ with unitary central character and its transfer $\pi_V$, the
conclusion near zero on this locus is
$$
 I^{\tilde G,\mathcal E}_{\mathbf M'}(\pi'_V,z,X,\cdot)
   = I^{\tilde G}_{\tilde M}(\pi_V,z,X,\cdot).
$$
The common representation expansion is a finite complex linear combination
of tensor constituents, as on pp. 1198–1199. Its coefficients occur on both
sides by linearity of transfer. All identities are on the orbital quotients of
`Tests`. The tensor products of local classes are algebraic, as in `SemiGlobal`.

## One tensor constituent

`PlaceComparison` uses `src` and `tgt` as coordinates for the same test on
the ordinary and endoscopic sides. Its ordinary distribution is the row
$I_0$ of X.4.6 (1) on the top ambient group `g`. The endoscopic distribution
is the sum of stable rows on globally normalized transfers in `PlaceCharacter`.
The scalar used in splitting both sides is `PlaceSpaces.d`. `constant` uses
the same constant terms in both sets of coordinates and `compatible` expresses
their compatibility with stable transfer. The variables `height h v` are the
local heights over $X$, with $\mu$ the measure on the fibre of X.4.6. The
endoscopic local input takes the pair $(z,X_v)$ so that the linear maps of
transfer are fixed while the characters vary.

The hypotheses on `J`, `I`, `J₀`, `I₀`, `split` and `formula` are the
single-group inputs of `SemiGlobalStatement` from the twisted trace formula,
X.4.6, pp. 1197–1198. They include splitting of the non-invariant characters
and Levi maps, recursion and integrability at regular parameters. For local
elliptic bottoms smaller than the localizations of $\tilde M$, use these
inputs with the refined local splitting on both sides. The change of
coefficients is the one in `PlaceRegroupStatement`. `converges` gives
integrability of each stable term on the endoscopic side. The first
conclusion deduces the global equality at a regular parameter from equality
of the local rows on all the local test classes and heights.

## The neighborhood and the value at zero

For each place and upper Levi, `LocalTransferFamily` uses the decomposition
of X.4.5(ii), pp. 1195–1196. `χ` is the local central character, `π` the
class being compared, and `orig` and `trans` the two linear evaluations on
its Grothendieck space. The class of unitary central character lies in the
span of the indicated generators. Each generator has a neighborhood in
the global spectral space obtained by restricting its allowed local domain.
This neighborhood is independent of the local test and height. At regular
parameters the two separate evaluations on the generator are realized by
`ArthurTerm`, with the proper ambient geometric hypotheses of X.3.2 in its
relevant induction case. These are representation and descent inputs as in
`ArthurTrick`. The local comparison is a conclusion. A single neighborhood
works for the finitely many constituents, places and Levis and all tests.

`Extends` means convergence on every test along $S$ to a given linear
functional. The two distributions have exactly the same such extensions.
If zero lies in the closure of $S$, any pair of extensions agree. In the
remark on p. 1200 a sum of unitary representations on either side gives
its value at zero by local constancy. Taking that value as the limit gives
the other one by continuity. The analytic input of existence of that
one-sided limit and the accumulation condition are separate from the
transfer argument. No unitarity of the transferred representation is
inferred.
