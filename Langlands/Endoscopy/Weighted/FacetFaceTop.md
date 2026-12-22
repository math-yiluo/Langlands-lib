# The top term of the translated face weight

This module follows the first step of the proof of the lemma in §5.3 of
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées* (Ann. Inst. Fourier 59 (2009)), pp. 1786–1787, formulas
(1)–(2). The printed heading of the lemma is “Lemme 5.1”. Let
\(M\subseteq L\subseteq G\), let \(Q\) be the parabolic of `J` with Levi
\(L\), and let `L : J.Slice s v d` be a slice. `Slice.integral` is the
normalized double integral

\[
 \frac{\Delta_L(z)^{1/2}}{\operatorname{vol}(K_v)}
 \int_{K_v}\int_{T_z(F)\backslash L(F)}
 f_x(\operatorname{Ad}(l^{-1})z)\,v_M^Q(lx)\,dl\,dx ,
 \qquad f_x=\operatorname{rea}_L(\psi(H_Q(x),\rho(x))),
\]

of `FacetFaceAverage`. Waldspurger expands \(v_M^Q(lx)\) by §4.7(3) and
separates the term of \(Q\) itself. That term is \(J^L_M(z,\operatorname{rea}_L(\varphi))\)
for the averaged test \(\varphi\). The other terms are indexed by the inner
faces \(Q'\subsetneq Q\). This module proves this identity in Lean.

## Hypotheses

The identity `Slice.integral_eq_value_add` has the following hypotheses.

- `hd`: the grade `s.grade v d` of \(L\) is finite.
- `hc`: the rational orbit of `J.point z` under \(L(F)\) is closed. It gives
  the integrability of every locally constant weight against an inflated
  test (`Slice.integrable_test`), by `RationalLie.closedOrbitEmbedding`
  and the compact support of the inflated test.
- `hS : J.Splits Q'`: the splitting of `FacetWeightSplit` for a family `Q'`
  of parabolic data of inner faces `a : Fin b → InnerFace S T q`. For all
  \(g,x\) it reads
  \[
   v_M^Q(gx)=v_M^Q(g)+\sum_j v_M^{Q_j}(g)\,u^Q_{Q_j}\bigl(H_{Q_j}(gx)-H_{Q_j}(g)\bigr).
  \]
- `hL`: for every \(l\in L(F)\), the face weight `J.faceWeight` at the image
  of \(l\) equals the Arthur weight of the parabolics `L.parabolics` of \(L\)
  with Levi \(M\) at \(l\). This is the equality \(v^Q_M(l)=v^L_M(l)\) used in
  the source at the start of p. 1787. It is taken as a hypothesis in the form
  displayed in the signature.

## Definitions

- `innerWeight J Q' z hz j x` is the function
  \(l\mapsto v^{Q_j}_M(l)\,u^Q_{Q_j}(H_{Q_j}(lx)-H_{Q_j}(l))\) on
  \(T_z(F)\backslash L(F)\). Left multiplication by \(M(F)\) leaves both
  factors unchanged (`faceWeight_mul`, `heightVector_sub_mul`), so the
  function descends to the quotient. The hypothesis `hz` places the
  stabilizer inside \(M(F)\).
- `Slice.innerShifted L z hz m Q' j x φ` is
  \(\Delta_L(z)^{1/2}\int_{T_z\backslash L}\operatorname{innerWeight}\cdot
  \operatorname{rea}_L(\varphi)(\operatorname{Ad}(l^{-1})z)\,dl\). This is the
  inner integral of the term of \(Q_j\) in §5.3(1).
- `Slice.innerTerm L z hz m Q' U i ψ j` is the average over \(K_v\) of
  `innerShifted` at \(x\). The test is \(\psi(H_Q(x),\rho(x))\), in the same
  form as `Slice.integral`. It is the term of \(Q_j\) in §5.3(1), divided by
  \(\operatorname{vol}(K_v)\).

## The identity

`Slice.integral_eq_value_add` states

\[
 \texttt{L.integral}\;z\;hz\;m\;U\;i\;\psi
 = \texttt{L.value}\;z\;hz\;m\;(\texttt{J.meanTest}\;U\;i\;\psi)
 + \sum_j \texttt{L.innerTerm}\;z\;hz\;m\;Q'\;U\;i\;\psi\;j .
\]

The proof proceeds in four steps.

1. `weight_one_eq` uses `hL` and `LocalParabolics.weight_vertices` to
   identify the untranslated weight `J.vertices z hz 1` with the weight of
   `L.parabolics`. `weight_split` then applies `hS` to \(g=l\) on the
   quotient, which gives the weight of `Slice.shifted` at \(x\) as the
   weight of `Slice.value` plus \(\sum_j\) `innerWeight`.
2. `shifted_eq_value_add` integrates step 1 against the inflated test on
   the quotient. The integrals split by `integral_add` and
   `integral_finsetSum`. Every summand is integrable by `integrable_test`.
   The weight of `Slice.value` is locally constant
   (`locallyConstant_valueWeight`), and so is every `innerWeight`
   (`locallyConstant_innerWeight`), since right multiplication of \(l\) by a
   small open subgroup of \(L(F)\) keeps every height. The result reads
   \(\texttt{shifted}\,x\,\varphi=\texttt{value}\,\varphi+\sum_j\texttt{innerShifted}\,j\,x\,\varphi\).
3. `inflate_eq_sum` and `value_eq_sum` show that `Slice.value` is linear in
   the test on the finite grade:
   \(\texttt{value}\,\varphi=\sum_c\varphi(c)\,\texttt{value}(\delta_c)\).
4. In `integral_eq_value_add`, the integrand of `Slice.integral` on \(K_v\)
   is rewritten by steps 2 and 3. The \(K_v\)-integral then splits into
   integrable pieces. Every piece is locally constant on the compact open
   \(K_v\) (`integrableOn_compact_of_locallyConstant`). For the value
   pieces this follows from `locallyConstant_label` of `FacetMean`. For the
   inner pieces it follows from the label together with
   `innerWeight_eq_of_mem`, since `innerWeight` does not change when \(x\)
   is multiplied on the right by the special compact. For each \(c\) in the
   grade, `integral_mean` of `FacetMean` turns the normalized integral of
   \(x\mapsto\psi(H_Q(x),\rho(x))(c)\) into `meanTest` at \(c\). This is the
   computation following (2) in the source. Linearity (step 3) reassembles
   these values into `value (meanTest ψ)`. The remaining pieces are
   `innerTerm` by definition.

## Auxiliary lemmas

- `heightVector_mul_levi`: a left factor from \(L(F)\) translates the height
  vector of \(Q\) by its valuation height.
- `heightVector_mul_integral`: right multiplication by the special compact
  preserves the height vector.
- `heightVector_sub_mul`: a left factor from \(M(F)\) cancels in differences
  of heights.
- `Slice.value_eq` and `Slice.shifted_eq` unfold `Slice.value` and
  `Slice.shifted` to their orbital integrals.
