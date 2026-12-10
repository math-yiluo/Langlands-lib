# Integral prime frames at geometric points of every characteristic

## Setup

Let \(D\) be the Harris central simple unitary datum with signature charts \(C\), \(A\) its
algebra over the CM field \(K\), and \(p\) a prime; write \(B=\mathbb Q_p\otimes_{\mathbb Q}A\)
and \(\psi\) for the base change to \(\mathbb Q_p\) of the Harris PEL form
(`harrisHodgePELFormBaseChange`). Fix the tensor, Picard and polarization prerequisites
`P : PolarizedFiniteLevel.Prerequisites` and a proof
`compatibility : RelativeFiniteWeilTransitionStatement` of the relative finite Weil transition
statement; `P` determines the dual \(Y^\vee=\)`W.dual P`, the polarization predicate and the
rational adjoint, and `compatibility` enters the Weil form used in the frame. Let \(Y/S\) be an
abelian scheme over a quasi-separated scheme (in universe zero), with a dual witness `W`, a
rational action \(i:A\to\operatorname{End}^0(Y)\) (a unital \(\mathbb Q\)-algebra homomorphism)
and an actual homomorphism \(\mu:Y\to\)`W.dual P`, and let \(t:\operatorname{Spec}\Omega\to S\)
be a geometric point, with \(\Omega\) algebraically closed of any characteristic.

Both definitions below assume:

- `hμ`: \(\mu\) is a polarization;
- `hiso`: the class of \(\mu\) in the homomorphisms localized at \(p\) is a quasi-isogeny
  there (invertible up to prime-to-\(p\) isogeny);
- `hcompat`: the rationalization \(\mu_0\) of \(\mu\) is compatible with \(i\) for the positive
  involution of the Harris PEL algebra and the Rosati involution (`IsInvolutionCompatible`
  for the star structure `auxiliaryStarRing D C`);
- `hdim`: \(Y\) has relative dimension \([E:\mathbb Q]\,n^2\);
- `hp`: \(p\) is a unit in \(\Gamma(S,\top)\).

Both produce a prime frame (`PrimeWeilHom0Frame` for \(\mu_0\) and the Harris PEL form) at
\(t\): an isomorphism \(f:B\cong V_pY_t\), linear over \(A\otimes\mathbb Q_p\), carrying \(\psi\)
to the \(p\)-adic Weil form of \(\mu_0\) up to an isomorphism of \(\mathbb Q_p\) with the
rational Tate twist; they differ in how the integral structure at \(p\) is given. Write
\(T_pY_t\subseteq V_pY_t\) for the integral Tate image.

## The frame in given charts

`geometricChartPrimeFrame P W i μ compatibility t charts hunram Λ₀ hΛ₀ hdual O hO hμ hiso hcompat
horder hdim hp` takes moreover:

- `charts : PlaceCharts K A (rationalPrimePlace p) n`: isomorphisms
  \(K_w\otimes_KA\cong M_n(K_w)\) of \(K_w\)-algebras at the places \(w\mid p\) of \(K\), whose
  product is the chart \(\varepsilon:B\cong\prod_{w\mid p}M_n(K_w)\) (`padicMatrixChart`);
- `hunram`: \(K\) is unramified at \(p\);
- a full \(\mathbb Z_p\)-lattice \(\Lambda_0\subseteq B\) (`Submodule.IsLattice`) with
  `hΛ₀`: every \(a\in B\) with \(\varepsilon(a)\in\prod_w M_n(\mathcal O_w)\)
  (`integralMatrixOrder`) satisfies \(a\Lambda_0\subseteq\Lambda_0\), and `hdual`:
  \(\Lambda_0\) is self-dual for \(\psi\);
- a subset \(O\subseteq A\) with `hO`: every \(a\in B\) with
  \(\varepsilon(a)\in\prod_wM_n(\mathcal O_w)\) lies in the \(\mathbb Z_p\)-span of
  \(\{1\otimes o:o\in O\}\), and `horder`: every element of \(O\) acts, through \(i\), by an
  endomorphism of \(Y\) localized at \(p\) (`EndP p Y`).

Its frame satisfies \(f(x)\in T_pY_t\iff x\in\Lambda_0\) for all \(x\in B\), so it carries
\(\Lambda_0\) onto \(T_pY_t\).

## The frame for a prime-local datum

Let `Dat : HarrisKottwitzPrimeLocalDatum D C p` be the local datum at \(p\) (the
\(\mathbb Z_{(p)}\)-order `Dat.order` of \(A\) and the self-dual reference lattice
`Dat.lattice` in \(B\)) and `Kp : PrimeLocalHyperspecialLevel D C p Dat`. The application
`geometricIntegralPrimeFrame P W i μ compatibility t Kp hμ hiso hcompat horder hdim hp`, where
`horder` says that every element of `Dat.order` acts through `EndP p Y`, gives a frame carrying
`Dat.lattice` onto \(T_pY_t\) (`primeFrameLattice … = integralImage`).

This is the version without a characteristic assumption, and without an integral tuple, of
`integralPrimeFrame` in `Langlands.Shimura.PEL.HarrisKottwitzIntegralPrimeFrame`, where the
abelian scheme is part of an integral Harris tuple over \(\mathcal O_K\otimes\mathbb Z_{(p)}\),
the base maps to \(\operatorname{Spec}K\) and \(\Omega\) has characteristic zero. Here \(t\) may
lie over a prime of positive characteristic different from \(p\).

## Source

In Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
(1992), §5, pp. 389–391, a prime \(q\) is fixed and the finite adeles are taken with the
\(q\)-factor omitted, on the characteristic-zero fibre as well; a level structure on an abelian
scheme over a connected base is a right \(K^q\)-orbit of algebra-linear similitudes from the
model module to the Tate module away from \(q\) (preserving the alternating forms up to a
scalar), and this orbit is required to be fixed by the étale fundamental group of the base
(pp. 390–391). The declarations here do not construct such an orbit: they construct a frame at
an individual auxiliary prime \(p\), distinct from \(q\) in that application, at a single
geometric point, when the stated local hypotheses hold at \(p\); the frame both matches the
forms up to a scalar and carries the self-dual lattice onto \(T_pY_t\). The chart form allows
the lattice and the order to come from global data, as at all but finitely many \(p\).

## Proof

For `geometricChartPrimeFrame`: the hypothesis `hp` maps to the global sections of
\(\operatorname{Spec}\Omega\), so \(p\neq0\) in \(\Omega\). `harrisRegularTateEquiv` (module
`Langlands.Shimura.PEL.HarrisRegularTateGeometric`), applied to `charts`, identifies
\(V_pY_t\) with the regular module \(B\). `geometricPrimeWeilFormOfNeZero_properties` (module
`Langlands.AbelianScheme.Tate.WeilPrimeScalarLatticeGeometric`) shows that the scalar Weil form
of \(\mu\), for the integral twist trivialization
`TateTwist.geometricPrimeTwistTrivializationOfNeZero`, is alternating and nondegenerate, and
that \(T_pY_t\) is self-dual for it; `geometricPrimeTateImage_isLattice` shows \(T_pY_t\) is a
full lattice. The compatibility `hcompat` and `primeWeilAlongHom0_adjoint` give the adjunction
identity for the form, first for \(1\otimes a\) with \(a\in A\) and then by linearity on \(B\).
By `horder` and `Tate.PrimeAdic.homPToHom0_preserves_prime_image`, every \(1\otimes o\),
\(o\in O\), preserves \(T_pY_t\).

Pulled back along the regular-module identification, \(T_pY_t\) becomes a self-dual full
lattice \(N\subseteq B\) stable under left multiplication by the \(1\otimes o\), hence by their
\(\mathbb Z_p\)-span, hence, by `hO`, by every element with integral chart image.
`regularPadicLatticeIsometry` (with `hunram`, `hΛ₀`, `hdual`) then gives a unit acting by right
multiplication that carries \(\Lambda_0\) onto \(N\) and identifies \(\psi\) with the
pulled-back form. Composing right multiplication by this unit with the regular-module
identification gives the frame, linear over \(A\otimes\mathbb Q_p\) because left and right
multiplication commute; membership of \(f(x)\) in \(T_pY_t\) is membership of \(x\) times the
unit in \(N\), that is, of \(x\) in \(\Lambda_0\). The proof follows that of
`integralPrimeFrame` step by step.

For `geometricIntegralPrimeFrame`: take the charts of `Dat.completedOrderChart` for the charts
of the hyperspecial level `Kp`, in which an element has integral chart image exactly when it lies
in the \(\mathbb Z_p\)-span of \(1\otimes\)`Dat.order`; take `hunram` from `Kp`,
\(\Lambda_0=\)`Dat.lattice` (stable by `mul_mem_of_completedOrderSpan`, self-dual by
`Dat.lattice_selfDual`) and \(O=\)`Dat.order`. Since the frame is bijective, the preimage
condition \(f(x)\in T_pY_t\iff x\in\)`Dat.lattice` is the equality of the image of `Dat.lattice`
with \(T_pY_t\).
