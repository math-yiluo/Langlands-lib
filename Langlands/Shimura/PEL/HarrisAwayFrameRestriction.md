# `ℓ`-adic frames obtained from away frames

Fix a natural number \(p\neq 0\), an abelian scheme \(A\) over a scheme \(S\)
with the dual-scheme data of
`Langlands/Shimura/PEL/HarrisKottwitzAssembleWeilFrame.lean`, an
\(S\)-scheme \(T\), a rational homomorphism \(\lambda\) from \(A\) to its
dual, a \(\mathbb Q\)-algebra \(B\) acting on \(A\) through
\(i : B\to\operatorname{End}^0(A)\), a \(B\)-module \(V\) over
\(\mathbb Q\) with a bilinear form \(\psi\), and a finite
\(\mathbb Q\)-basis \(b\) of \(V\). Write \(\mathbb A^p_f\) for
`PrimeToFiniteAdeles p`, \(v\) for a retained place (`PrimeToFinitePlace p`)
and \(\ell=\) `placePrime p v` for its prime.

An away Weil frame (`AwayWeilHom0Frame`) is a
\(B\otimes\mathbb A^p_f\)-linear isomorphism
\(\xi:\mathbb A^p_f\otimes V\cong V^p(A_T)\) that carries \(\psi\) to the
away Weil form of \(\lambda\) up to an \(\mathbb A^p_f\)-linear isomorphism
\(\tau:\mathbb A^p_f\cong\mathbb Q\otimes\hat{\mathbb Z}^p(1)\); an
\(\ell\)-adic Weil frame (`PrimeWeilHom0Frame ℓ`) is the same with
\(\mathbb Q_\ell\) in place of \(\mathbb A^p_f\). The module
`Langlands/Shimura/PEL/HarrisAwayFrameAssembly.lean` assembles an away frame
from \(\ell\)-adic frames. This module goes the other way: it restricts an
away frame to an \(\ell\)-adic frame at one retained place and shows that
the restriction is integral for a lattice whenever the away frame is.

## Integral away Tate vectors

In the namespace `Langlands.GroupScheme.Tate.AwayPlace`, for a commutative
group object \(G\) over \(S\):

- `mem_range_toRational_iff G T p z`: a rational away Tate vector \(z\) is the
  image under `toRational` of an integral away Tate vector exactly when every
  \(\ell\)-adic coordinate `tateEval G T p v z` lies in the integral
  \(\ell\)-adic Tate module `PrimeAdic.integralImage`. The forward direction
  is `rationalToPrime_toRational`; for the converse the proof chooses integral
  lifts of the coordinates, glues them with the surjection of
  `awayPrimeProductComparison` and compares coordinates with `ext_tateEval`.
- `mem_awayIntegralImage_iff_exists`: the same statement for the subgroup
  `awayIntegralImage G T p` of
  `Langlands/Shimura/PEL/HarrisAwayFrameIntegralOrbit.lean`, which is defined
  by the coordinate condition.

## Single-place adeles and tensors

In the namespace `Langlands.Global.PrimeToFiniteAdeleCoordinates`:

- `ofPadicSingle p b v x` is the tensor in \(\mathbb A^p_f\otimes V\) whose
  coordinate `padicEvalTensor p v` is \(x\in\mathbb Q_\ell\otimes V\) and
  whose coordinates at the other retained places vanish
  (`padicEvalTensor_ofPadicSingle_self`,
  `padicEvalTensor_ofPadicSingle_of_ne`). It is built with `ofPadic p b`.
- `awayIdempotent p v` is the adele with coordinate \(1\) at \(v\) and \(0\)
  elsewhere, and `awayIdempotentCompl p v` the adele with coordinate \(0\) at
  \(v\) and \(1\) elsewhere; the four `padicEval_awayIdempotent*` lemmas give
  their coordinates.

## The `ℓ`-adic map of an away frame

In the namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple`,
for an away frame \(\xi\):

- `primeMapOfAway ξ b v x` is the \(\ell\)-adic Tate coordinate at \(v\) of
  \(\xi\bigl(\)`ofPadicSingle p b v x`\(\bigr)\).
- `tateEval_awayFrame_eq hp ξ b v y`: for every
  \(y\in\mathbb A^p_f\otimes V\), the \(\ell\)-adic Tate coordinate at \(v\)
  of \(\xi(y)\) is `primeMapOfAway ξ b v` of the coordinate
  `padicEvalTensor p v y`. In the proof, \(y'=y-\)`ofPadicSingle` of the
  coordinate of \(y\) at \(v\) has zero coordinate at \(v\), so it is fixed by
  \(1\otimes\)`awayIdempotentCompl p v` (checked with `ext_padicEvalTensor`).
  Since \(\xi\) is \(B\otimes\mathbb A^p_f\)-linear and the Tate coordinate is
  semilinear (`tateEval_primeToFiniteAdeleAlgebraAction`), the coordinate of
  \(\xi(y')\) at \(v\) is multiplied by the coordinate \(0\) of that adele,
  so it vanishes.
- Consequently `primeMapOfAway` is additive (`primeMapOfAway_add`) and sends
  \(0\) to \(0\) (`primeMapOfAway_zero`), and the coordinates of
  \(\xi\bigl(\)`ofPadicSingle p b v x`\(\bigr)\) at the places \(w\neq v\)
  vanish (`awayFrame_ofPadicSingle`).
- `primeEquivOfAway hp ξ b v` is a \(B\otimes\mathbb Q_\ell\)-linear
  isomorphism \(\mathbb Q_\ell\otimes V\cong V_\ell(A_T)\) whose underlying
  map is `primeMapOfAway ξ b v` (`primeEquivOfAway_apply`). Its inverse sends
  \(z\) to the coordinate at \(v\) of \(\xi^{-1}\) applied to the away Tate
  vector with coordinate \(z\) at \(v\) and \(0\) elsewhere
  (`GroupScheme.Tate.AwayPlace.ofTate`). Linearity on a pure tensor
  \(d\otimes r\) lifts \(r\in\mathbb Q_\ell\) to the adele with coordinate
  \(r\) at \(v\) and \(0\) elsewhere and applies `tateEval_awayFrame_eq`
  together with the two semilinearity lemmas
  `padicEvalTensor_scalarExtensionAlgebraAction` and
  `tateEval_primeToFiniteAdeleAlgebraAction`. The inverse laws follow from
  `tateEval_awayFrame_eq`, `awayFrame_ofPadicSingle` and `ext_tateEval`.

## The `ℓ`-adic frame and its integrality

- `nonempty_twistTrivialization_of_isAlgClosed t hΩ w`: at a point
  \(t:\operatorname{Spec}\Omega\to S\) with \(\Omega\) algebraically closed
  and every retained prime nonzero in \(\Omega\), each \(\ell\)-adic Tate twist
  `TateTwist.Integral Γ(T, ⊤) ℓ` of \(T=\) `Over.mk t` is isomorphic to
  \(\mathbb Z_\ell\); this is
  `TateTwist.geometricPrimeTwistTrivializationOfNeZero`.
- `primeFrameOfAway hp ξ b htw v : PrimeWeilHom0Frame ℓ …` is
  `primeEquivOfAway hp ξ b v` as an \(\ell\)-adic Weil frame, under the
  hypothesis `htw` that the \(\ell\)-adic Tate twists of \(T\) at all retained
  places are isomorphic to \(\mathbb Z_\ell\). Its values are
  `primeMapOfAway` (`primeFrameOfAway_apply`). For the form, let
  \(g\) be the \(\ell\)-adic twist coordinate at \(v\) of \(\tau(1)\) and
  \(t_0\) the rational extension `TateTwist.primeTwistTrivialization` of a
  chosen integral trivialization at \(v\). Then
  \(c=t_0^{-1}(g)\neq 0\): otherwise \(\tau(\)`awayIdempotent p v`\()\) would
  have all twist coordinates zero, hence vanish by `ext_twistEval` (which
  uses the integral trivializations at all retained places), although
  \(\tau\) is injective. With `formCompatible_iff` for \(t_0\) and the unit
  \(c\), the identity
  \[
  e_{\ell,\lambda}(f x, f y) = t_0\bigl(c\,\psi_{\mathbb Q_\ell}(x,y)\bigr),
  \qquad f=\text{`primeMapOfAway ξ b v`},
  \]
  follows from `twistEval_awayAdelicWeilAlongHom0BilinearMap`, the form
  identity of \(\xi\), the \(\mathbb A^p_f\)-linearity of \(\tau\),
  `TateTwist.AwayPlace.twistEval_primeToFiniteAdeleAction` and
  `padicEval_baseChange`.
- `primeMapOfAway_mem_integralImage_iff hp ξ b Lat hξ v x`: let `Lat` be a
  \(\mathbb Z\)-submodule of \(V\) and suppose \(\xi\) carries exactly the
  tensors of `awayIntegralSource p Lat` (those whose coordinates all lie in
  the \(\mathbb Z_\ell\)-spans of `Lat`) into `awayIntegralImage`. Then
  `primeMapOfAway ξ b v x` lies in the integral \(\ell\)-adic Tate module
  exactly when \(x\) lies in the \(\mathbb Z_\ell\)-span
  `Algebra.PadicLattice.padicSpan ℓ (TensorProduct.mk ℚ ℚ_[ℓ] V 1) Lat`.
  Apply the hypothesis to `ofPadicSingle p b v x`: all its coordinates except
  the one at \(v\) vanish, on the source side and, by
  `awayFrame_ofPadicSingle`, on the Tate side.
- `primeFrameOfAway_isIntegralFor`: over a point
  \(s:\operatorname{Spec}\Omega\to S\) of a scheme in the lowest universe,
  the same hypothesis gives the condition `PrimeWeilHom0Frame.IsIntegralFor`
  of `Langlands/Shimura/PEL/PrimeWeilFrameLift.lean` for
  `primeFrameOfAway hp ξ b htw v` and `Lat`.

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a level structure of type
\(K^p\) is an orbit of isomorphisms
\(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of skew-Hermitian
\(B\)-modules, and for \(K^p=\prod_\ell K_\ell\) such an isomorphism is the
same as a family of \(\ell\)-adic isomorphisms
\(V\otimes\mathbb Q_\ell\to H_1(A_s,\mathbb Q_\ell)\), almost all integral.
This module formalizes one direction of that decomposition for a single
isomorphism: the \(\ell\)-component of an away frame is an \(\ell\)-adic frame,
it is integral when the away frame is, and its similitude factor is the
\(\ell\)-component of the away one. It involves no subgroup, orbit or
monodromy condition. The arguments are those of the module and are not
taken from a specific statement in the literature.
