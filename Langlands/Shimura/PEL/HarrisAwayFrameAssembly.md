# Assembling an away Weil frame from `ℓ`-adic frames at all retained places

Fix a natural number \(p\neq 0\), an abelian scheme \(A\) over a scheme \(S\)
with the dual-scheme data of
`Langlands/Shimura/PEL/HarrisKottwitzAssembleWeilFrame.lean`, an
\(S\)-scheme \(T\), a rational homomorphism \(\lambda\) from \(A\) to its
dual, a \(\mathbb Q\)-algebra \(B\) acting on \(A\) through
\(i : B\to\operatorname{End}^0(A)\), a \(B\)-module \(V\) over
\(\mathbb Q\) with a bilinear form \(\psi\), and a finite
\(\mathbb Q\)-basis \(b\) of \(V\). Write
\(\mathbb A^p_f\) for `PrimeToFiniteAdeles p`, \(v\) for a retained place
(`PrimeToFinitePlace p`) and \(\ell=\) `placePrime p v` for its prime.

The Library defines an away Weil frame (`AwayWeilHom0Frame`) as a
\(B\otimes\mathbb A^p_f\)-linear isomorphism
\(\mathbb A^p_f\otimes V\cong V^p(A_T)\) onto the rational prime-to-\(p\)
Tate module that carries \(\psi\) to the away Weil form of \(\lambda\)
up to an \(\mathbb A^p_f\)-linear isomorphism
\(\mathbb A^p_f\cong\mathbb Q\otimes\hat{\mathbb Z}^p(1)\). It defines an
\(\ell\)-adic Weil frame (`PrimeWeilHom0Frame ℓ`) in the same way with
\(\mathbb Q_\ell\) in place of \(\mathbb A^p_f\). This module builds an
away Weil frame out of \(\ell\)-adic frames at all retained places, provided
almost all of them are integral for the lattice spanned by \(b\) and the
twist isomorphisms are integral and compatible with one adelic scalar. The
coordinates used are those of `Langlands/Global/PrimeToFiniteAdeleCoordinates.lean`
(source side) and `Langlands/AbelianScheme/Tate/AwayPlaceCoordinates.lean`
(Tate side).

## Coordinates of the source and of the actions

- `tensorPadicEval p B v` is the \(\mathbb Q\)-algebra map
  \(B\otimes\mathbb A^p_f\to B\otimes\mathbb Q_\ell\) induced by
  `padicEval p v` (`tensorPadicEval_tmul`).
- `padicEvalTensor_scalarExtensionAlgebraAction`: the coordinate
  `padicEvalTensor p v` of \(\mathbb A^p_f\otimes V\) is semilinear for the
  actions `scalarExtensionAlgebraAction` of \(B\otimes\mathbb A^p_f\) and
  \(B\otimes\mathbb Q_\ell\) along `tensorPadicEval p B v`.
- `padicEval_baseChange ψ v x y`: the \(\ell\)-adic coordinate of
  \(\psi_{\mathbb A^p_f}(x,y)\) is \(\psi_{\mathbb Q_\ell}\) of the
  coordinates of \(x\) and \(y\).
- `tateEval_primeToFiniteAdeleAlgebraAction`: the \(\ell\)-adic Tate
  coordinate `GroupScheme.Tate.AwayPlace.tateEval` is semilinear for the
  action `Tate.primeToFiniteAdeleAlgebraAction` of
  \(B\otimes\mathbb A^p_f\) on \(V^p(A_T)\) and the action
  `primeTateAlgebraAction` of \(B\otimes\mathbb Q_\ell\) on \(V_\ell(A_T)\),
  along `tensorPadicEval p B v`. The proof combines the compatibility of
  the coordinates with rational homomorphisms (`tateEval_homMap`) and with
  the \(\mathbb A^p_f\)-action (`tateEval_primeToFiniteAdeleAction`).
- `twistEval_awayAdelicWeilAlongHom0BilinearMap`: the \(\ell\)-adic twist
  coordinate `TateTwist.AwayPlace.twistEval` of the away Weil form
  \(e^p_\lambda(x,y)\) is the \(\ell\)-adic Weil form
  `primeRationalWeilAlongHom0BilinearMap` of the \(\ell\)-adic Tate
  coordinates of \(x\) and \(y\). This is the Library's projection formula
  `rationalAwayToPrime_rationalWeilBilinearMap` together with
  `tateEval_homMap`.

## Families of `ℓ`-adic frames

A term `F : AwayFrameFamily p … B i V ψ b` consists of

- `F.frame v`, an \(\ell\)-adic Weil frame for each retained place \(v\);
- `F.integral`: for all but finitely many \(v\), the frame carries
  \(x\in\mathbb Q_\ell\otimes V\) into the integral Tate module
  `GroupScheme.Tate.PrimeAdic.integralImage` exactly when \(x\) lies in the
  \(\mathbb Z_\ell\)-span `Algebra.PadicLattice.padicSpan` of the lattice
  spanned by \(b\);
- `F.twist v`, a \(\mathbb Z_\ell\)-linear isomorphism
  \(\mathbb Z_\ell\cong\) `TateTwist.Integral Γ(T, ⊤) ℓ` for each \(v\);
- `F.scale`, a unit of \(\mathbb A^p_f\);
- `F.form`: for all \(v\) and all \(x,y\in\mathbb Q_\ell\otimes V\),
  \[
  e_{\ell,\lambda}(F_v x, F_v y)
    = \tau_v\bigl(c_v\,\psi_{\mathbb Q_\ell}(x,y)\bigr),
  \]
  where \(\tau_v\) is `TateTwist.primeTwistTrivialization ℓ (F.twist v)`,
  the rational extension of `F.twist v`, and \(c_v\) is the \(\ell\)-adic
  coordinate `padicEval p v` of `F.scale`.

The similitude witnesses carried by the frames `F.frame v` are not used:
the field `F.form` replaces them.

## The assembly

- `F.tateMap x` is the vector of \(V^p(A_T)\) whose \(\ell\)-adic
  coordinates are `(F.frame v).1 (padicEvalTensor p v x)`. It exists by
  `GroupScheme.Tate.AwayPlace.ofTate`, because the coordinates of \(x\)
  lie in the \(b\)-lattice at almost every place
  (`padicEventuallyIntegral_padicEvalTensor`) and `F.integral` sends them
  into the integral Tate module there (`tateEval_tateMap`).
- `F.sourceMap y` is the tensor in \(\mathbb A^p_f\otimes V\) whose
  coordinates are the frame preimages of the coordinates of \(y\). It
  exists by `ofPadic`, using `eventually_tateEval_mem` and `F.integral`
  (`padicEvalTensor_sourceMap`).
- `F.tateEquiv hAway hp` is the \(B\otimes\mathbb A^p_f\)-linear
  isomorphism with these two maps as inverse functions. Additivity,
  semilinearity and the two inverse laws are checked coordinatewise with
  `ext_tateEval` and `ext_padicEvalTensor`, using the two semilinearity
  lemmas above.
- `F.assemble hAway hp : AwayWeilHom0Frame …` is `F.tateEquiv hAway hp`
  with the twist isomorphism \(a\mapsto\)
  `TateTwist.AwayPlace.twistTrivialization F.twist hp hAway (F.scale • a)`.
  The form identity is checked coordinatewise with `ext_twistEval`: at
  \(v\) both sides become
  \(\tau_v(c_v\,\psi_{\mathbb Q_\ell}(\cdot,\cdot))\) by
  `twistEval_awayAdelicWeilAlongHom0BilinearMap`, `F.form`,
  `twistEval_twistTrivialization` and `padicEval_baseChange`.
- `tateEval_assemble`: the \(\ell\)-adic coordinates of the assembled frame
  are the given frames applied to the coordinates of the source.

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a level structure of type
\(K^p\) on an abelian scheme over a connected base is a \(K^p\)-orbit of
isomorphisms \(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of
skew-Hermitian \(B\)-modules at a geometric point \(s\). Each such
isomorphism carries one alternating form to a scalar multiple of the
other, and the orbit must be fixed by \(\pi_1(S,s)\). This module
constructs a single isomorphism of this kind, in the Library's form
`AwayWeilHom0Frame`. It involves no subgroup, orbit or monodromy
condition; orbits and level structures are formalized separately, by
`AwayLevel` in `Langlands/Shimura/PEL/HarrisKottwitzPrimeToLevel.lean`.

The construction uses the description of \(V^p(A)\) as the restricted
product of the \(V_\ell(A)\) relative to the \(T_\ell(A)\). A family of
\(\ell\)-adic isomorphisms, almost all integral for a fixed lattice,
defines an isomorphism over \(\mathbb A^p_f\). The similitude factor is
written as an adelic unit times integral twist trivializations. This
formulation is that of the module and is not taken from a specific
statement in the literature.
