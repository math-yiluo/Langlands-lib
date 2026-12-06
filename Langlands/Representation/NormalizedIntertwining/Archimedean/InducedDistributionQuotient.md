# Parabolic induction of distributional quotients

Lean module `Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotient`.

The module defines a Levi product transform and states, as the proposition
`InducedDistributionQuotientFor F`, that block-by-block distributional quotient maps from
principal series of continuous characters induce a quotient map of `K`-finite induced
representations. The module
states this proposition and does not prove it.

## Notation

Write \(G=\mathrm{GL}_N(F)\) for \(F=\mathbb R\) or \(\mathbb C\) (the Lean field parameter is
`RCLike F`), and \(K=\mathrm{O}(N)\) or \(\mathrm U(N)\), the subgroup `unitaryCompact F N`.
The Lie algebra \(\mathfrak g=\mathfrak{gl}_N(F)\) is taken over \(\mathbb R\). Right
translation is \(R(g)f(x)=f(xg)\) (`Whittaker.rightTranslation`), and \(R(X)f(x)\) is the
derivative of \(t\mapsto f(x\exp(tX))\) at \(0\) (`rightDerivative (matrixModel F N) X f`).
For a word \(D=[X_1,\ldots,X_l]\), `iteratedRightDerivative F D` is
\(R(X_1)\cdots R(X_l)\).

A block shape `B : BlockShape N` is a composition \(N=N_1+\cdots+N_m\), numbered
consecutively by `B.indexEquiv`: position \(a\) of block \(i\) is the coordinate
\(N_1+\cdots+N_{i-1}+a\). Let \(P=MU\) be the standard upper block parabolic, with Levi
\(M=\prod_i\mathrm{GL}_{N_i}(F)\) embedded block diagonally (`B.leviEmbedding F`), and
\(K_M=\prod_i K_{N_i}=M\cap K\). For blocks \(\pi=(\pi_i)\) of shape `B` (a `Blocks F B`)
and \(s\in\mathbb C^m\), `inducedSpace π s` is the space of smooth functions \(f\) on \(G\)
all of whose iterated right derivatives \(h\) satisfy \(h(ug)=h(g)\) for \(u\in U\) and have
every slice

\[
  m\longmapsto \Bigl(\prod_i|\det m_i|_F^{s_i}\,\delta_P(m)^{1/2}\Bigr)^{-1} h(mg)
\]

in `leviProduct π`, the span of the functions \(m\mapsto\prod_i v_i(m_i)\) with \(v_i\) in
the space of \(\pi_i\). Here \(|x|_F=\lVert x\rVert^{[F:\mathbb R]}\). Its subspace of
\(K\)-finite functions is `inducedKFinite π s`, the \((\mathfrak g,K)\)-module \(I(\pi,s)_K\).

`principalSeries F n χ` is the smooth principal series of \(\mathrm{GL}_n(F)\) induced from
the upper triangular Borel subgroup by the characters \(\chi_0,\ldots,\chi_{n-1}\), normalized
by \(\delta^{1/2}\). `distributionTransform F D c ν` is the transform
\(f\mapsto\bigl(g\mapsto\sum_j c_j\int_{K}(R(D_j)R(g)f)(k)\,d\nu_j(k)\bigr)\) of
`PrincipalSeriesDistributionQuotient`; see
[PrincipalSeriesDistributionQuotient.md](PrincipalSeriesDistributionQuotient.md).

## `blockLieEmbedding`

For a block \(i\) and \(X\in\mathfrak{gl}_{N_i}(F)\), `blockLieEmbedding B i X` is the
\(N\times N\) matrix whose diagonal block \(i\) is \(X\), all other entries being zero:
`Matrix.blockDiagonal'` of `Pi.single i X`, reindexed by `B.indexEquiv`. It is the
differential of the inclusion of the \(i\)-th factor of \(M\) in \(G\), with the same
reindexing as `B.leviEmbedding`.

## `leviWord`

For words \(D_i\) in \(\mathfrak{gl}_{N_i}(F)\), one for each block, `leviWord B D` is the
word in \(\mathfrak{gl}_N(F)\) obtained by embedding the letters of \(D_i\) with
`blockLieEmbedding B i` and concatenating the results in the order \(i=1,\ldots,m\).

## `leviDistributionTransform`

Let \(r_i\in\mathbb N\) and, for every block \(i\) and \(0\le j<r_i\), a word
\(D_i(j)\) in \(\mathfrak{gl}_{N_i}(F)\), a coefficient \(c_i(j)\in\mathbb C\) and a
positive measure \(\nu_i(j)\) on \(K_{N_i}\), for a measurable structure supplied on every
\(K_n\). For \(f:G\to\mathbb C\), `leviDistributionTransform B D c ν f` is

\[
  g\longmapsto\sum_{j}\Bigl(\prod_i c_i(j_i)\Bigr)\int_{K_M}
     \bigl(R(D_j)\,R(g)f\bigr)(k)\;d\Bigl(\bigotimes_i\nu_i(j_i)\Bigr)(k),
\]

where \(j=(j_i)\) runs over the families with \(0\le j_i<r_i\), \(D_j\) is
`leviWord B (fun i => D i (j i))`, the measure is `Measure.pi` of the \(\nu_i(j_i)\) on
\(K_M=\prod_i K_{N_i}\), and \(k=(k_i)\) is evaluated through `B.leviEmbedding F`.
The integral is Lean's Bochner integral, which is \(0\) for a non-integrable integrand. For
arbitrary measures and functions the transform is this integral and nothing more.

Suppose now, as in the proposition below, that every \(\nu_i(j)\) is a finite Borel measure
and every letter is skew-Hermitian, and let \(f\) be smooth. Then \(\exp(tX)\in K_M\) for each
letter \(X\) of \(D_j\), so \(D_j\) differentiates only along \(K_M\), and the transform is
\(g\mapsto\Lambda\bigl((R(g)f)|_{K_M}\bigr)\) for the finite-order distribution
\(\Lambda=\sum_j\prod_ic_i(j_i)\,\bigotimes_i\bigl(R(D_i(j_i))^{\top}\nu_i(j_i)\bigr)\) on
\(K_M\), \(\varphi\mapsto\sum_j\prod_ic_i(j_i)\int_{K_M}R(D_j)\varphi\,d\bigl(\bigotimes_i
\nu_i(j_i)\bigr)\) for smooth \(\varphi\) on \(K_M\). It is finite on every smooth \(\varphi\)
because \(R(D_j)\varphi\) is bounded on the compact group \(K_M\) and the measures are
finite. On a smooth product function \(\prod_i\varphi_i(m_i)\) on \(M\), the derivative along a
concatenated word of block-embedded letters is the product of the derivatives of the
factors, the product measure integrates a product as the product of the integrals, and
\(\sum_j\prod_i a_i(j_i)=\prod_i\sum_{j_i}a_i(j_i)\). So \(\Lambda\) applied to
\(m\mapsto\prod_i\varphi_i(m_i)\) gives the product over \(i\) of the distributions of the
single blocks.

## `InducedDistributionQuotientFor`

The proposition takes the Borel σ-algebra on every \(K_n\). It quantifies over \(N\), a
block shape \(B\), blocks \(\pi\) of shape \(B\), functions \(\chi_i:\mathbb N\to
F^\times\to\mathbb C\) for the blocks, data \(r,D,c,\nu\) as above, and blocks \(\tilde\pi\)
of the shape `singletons N` of \(N\) blocks of size one. Its hypotheses are:

1. every \(\chi_i(a)\) is a continuous character of \(F^\times\): it is continuous,
   \(\chi_i(a)(1)=1\) and \(\chi_i(a)(xy)=\chi_i(a)(x)\,\chi_i(a)(y)\);
2. every \(\nu_i(j)\) is a finite measure;
3. every letter \(X\) of every \(D_i(j)\) satisfies \(X^*=-X\), so lies in the Lie algebra of
   \(K_{N_i}\);
4. for each block \(i\), `distributionTransform F (D i) (c i) (ν i)` maps every function of
   `kFiniteFunctions (principalSeries F N_i (χ i)) (unitaryCompact F N_i)` into
   `(π i).KFinite`;
5. for each block \(i\), every function of `(π i).KFinite` is the transform of a function of
   that same \(K\)-finite principal series;
6. for every coordinate \(p\), lying at position \(a\) of block \(i\), the space of
   \(\tilde\pi_p\) is the line spanned by \(g\mapsto\chi_i(a)(\det g)\) on
   \(\mathrm{GL}_1(F)\).

The conclusion holds for every \(s\in\mathbb C^m\). Let \(\tilde s\in\mathbb C^N\) be
\(\tilde s_p=s_i\) for every coordinate \(p\) of block \(i\) (`B.coordinateBlock p`), and let
\(Q\) be `leviDistributionTransform B D c ν`. Then:

- \(Q\) maps `inducedKFinite π̃ s̃` into `inducedKFinite π s`;
- \(R(X)\,Qf=Q\,R(X)f\) for every \(f\) in `inducedKFinite π̃ s̃` and every
  \(X\in\mathfrak{gl}_N(F)\);
- every function of `inducedKFinite π s` is \(Qf'\) for some \(f'\) in
  `inducedKFinite π̃ s̃`.

Hypotheses 1, 4 and 5 are the form of the characters and of the quotient maps that
`PrincipalSeriesDistributionQuotientFor` provides for one block. Hypothesis 6 makes
\(I(\tilde\pi,\tilde s)\) the principal series of \(G\) induced from the upper triangular
Borel subgroup by the characters \(\chi_i(a)\,|\cdot|_F^{s_i}\) in the order of the
coordinates.

### Role of hypothesis 1

Hypothesis 6 fixes \(\chi_i(a)\) only through the line it spans, while
`principalSeries F N_i (χ i)` uses the values of \(\chi_i(a)\) themselves. Without
hypothesis 1 the proposition fails. Take \(N=1\), one block of size one, a continuous
character \(\gamma\) of \(F^\times\), \(\lambda\in\mathbb C\setminus\{0,1\}\) and
\(\chi_1(0)=\lambda\gamma\). Every \(f\) in `principalSeries F 1 (χ 1)` satisfies
\(f(ag)=\chi_1(0)(a)f(g)\); at \(a=1\) this reads \(f=\lambda f\), so \(f=0\). Let \(\pi_1\) be
the zero block, \(r_1=1\), \(D_1(0)\) the empty word, \(c_1(0)=1\) and \(\nu_1(0)\) the point
mass at \(1\), so that both transforms are the identity, and let \(\tilde\pi_1\) be spanned by
\(\gamma\circ\det\), which is the span of \(\chi_1(0)\circ\det\). Hypotheses 2–6 hold, and
\(I(\pi,s)_K=0\) since `leviProduct π` is zero, but \(g\mapsto\gamma(\det g)\,
|\det g|_F^{s}\) is a nonzero function of \(I(\tilde\pi,\tilde s)_K\) and \(Q\) is the
identity, so \(Q\) does not map \(I(\tilde\pi,\tilde s)_K\) into \(I(\pi,s)_K\).

When every \(\chi_i(a)\) is a character, hypothesis 6 makes the slice at \(g\) of a function
\(f\) of \(I(\tilde\pi,\tilde s)\), a function of \(m\) in the diagonal torus, a multiple of
\(\prod_{i,a}\chi_i(a)(m_{i,a})\); its value at \(m=1\) is \(f(g)\), so the multiple is
\(f(g)\prod_{i,a}\chi_i(a)(m_{i,a})\). Thus \(f\) transforms on the left under the diagonal
torus by the characters \(\chi_i(a)\) themselves, times \(|\cdot|_F^{s_i}\) and the modulus
factor, and this places the slices of step 3 below in the principal series of the blocks.

### Derivation

The proposition is internal to the Library. It is the statement that parabolic induction
carries the quotient maps \(T_i\) of the blocks to a quotient map of induced modules, for the
explicit operator \(Q\). The following argument derives it from induction in stages and
the compact picture of induced representations. Induction in stages is the double induction
formula (7.5) of Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Ch. VII §2, property (4), printed pp. 170–171, whose equivalence carries
\(F(\cdot,\cdot)\) to \(F(\cdot,1)\), as the slices below do; the compact picture, restriction
to \(K\) through \(G=KMAN\), is Ch. VII §1, printed p. 169 (retained source
`knapp-1986-representation-theory-semisimple-groups`). Wallach, *Real Reductive Groups I*
(1988), §5.2.1–5.2.2, printed pp. 140–141, describes the \(K\)-finite vectors of a smoothly
induced representation as the smooth induced functions whose restrictions to \(K\) are right
\(K\)-finite with values in a finite-dimensional space of \(K_F\)-finite vectors. Its proof
writes the right \(K\)-translates of \(f\) as \(R(k)f=\sum_ja_j(k)f_j\) with smooth \(a_j\)
and evaluates at \(1\): \(f(k)=\sum_ja_j(k)f_j(1)\). Induction in stages for \(K\) and
Frobenius reciprocity enter there only in the proof that the induced module is admissible.
That lemma assumes the inducing representation admissible and finitely generated, so step 4
below carries out the evaluation argument directly for slices on \(\mathrm{GL}_N(F)\), for
arbitrary blocks. The maps \(K\to V\) of step 4 form the representation of \(K\) induced from
\(K_M\) in the sense of Wallach §1.5.5, printed p. 31, whose (2) is Frobenius reciprocity
\(T\mapsto T(\cdot)(1)\) (retained source `wallach-1988-real-reductive-groups-i`).

1. *Equivariance.* By the description of \(Q\) through \(\Lambda\) above,
   \(Q(R(h)f)=R(h)(Qf)\) for \(h\in G\), from \(R(g)R(h)=R(gh)\). For smooth \(f\),
   differentiation under the integral sign, over the compact group \(K_M\) with finite
   measures, gives \(R(X)Qf=QR(X)f\), and \(Qf\) is smooth. In particular \(Q\) preserves
   \(K\)-finiteness.
2. *Left invariance.* For \(y\in K_M\subset M\) and \(u\in U\), \(yuy^{-1}\in U\). Hence
   \(Qf(ug)=Qf(g)\) when \(f\) is left \(U\)-invariant.
3. *Slices.* Let \(f\in I(\tilde\pi,\tilde s)_K\) and \(k\in K\), and put
   \(\Phi_k(m)=\bigl(\prod_i|\det m_i|_F^{s_i}\delta_P(m)^{1/2}\bigr)^{-1}f(mk)\) on \(M\).
   On the diagonal torus, the half sum of the positive roots of the Borel subgroup is that of
   the Borel subgroup of \(M\) plus that of \(P\): at position \(a\) of block \(i\),
   \(\tfrac{N-1}{2}-(N_1+\cdots+N_{i-1}+a)
   =\bigl(\tfrac{N_i-1}{2}-a\bigr)+\tfrac12\bigl(\sum_{l>i}N_l-\sum_{l<i}N_l\bigr)\).
   Since \(\tilde s\) is constant on blocks, \(\Phi_k\) lies in the smooth principal series
   of \(M\) induced by the characters \(\chi_i(a)\), which is the completed tensor product of
   the spaces `principalSeries F N_i (χ i)`. Right \(K\)-finiteness of \(f\) makes
   \(\Phi_k\) right \(K_M\)-finite: for \(y\in K_M\), \(\Phi_k(my)\) is the slice at \(1\)
   of \(R(yk)f\), evaluated at \(m\), and the translates \(R(yk)f\) lie in the
   finite-dimensional span of the \(K\)-translates of \(f\). A right \(K_M\)-finite function on
   \(K_M=\prod_iK_{N_i}\) with the left covariance under the diagonal elements of \(K_M\) is
   a finite sum of products of right \(K_{N_i}\)-finite functions with the corresponding
   covariance: expand in matrix coefficients of the irreducible representations
   \(\bigotimes_i\tau_i\) and average over the compact diagonal subgroup. By the Iwasawa
   decomposition of each factor, \(\Phi_k=\sum_r\prod_i\varphi_{r,i}\) with
   \(\varphi_{r,i}\) in the \(K\)-finite principal series of \(\mathrm{GL}_{N_i}(F)\).
   For \(y\in K_M\), \(|\det y_i|_F=1\), so the slice of \(Qf\) at \(k\) is
   \(\Lambda\) applied to the right translates of \(\Phi_k\), namely
   \(\sum_r\prod_iT_i\varphi_{r,i}\) with \(T_i\) the transform of block \(i\). By
   hypothesis 4 it lies in `leviProduct π`. Now let \(g=umk\) with \(u\in U\), \(m\in M\),
   \(k\in K\), and write \(\eta_s\) for `inducingCharacter B s`, so that
   \(\mathrm{slice}_g(h)(x)=\eta_s(x)^{-1}h(xg)\). Every \(x\in M\) normalizes \(U\) and
   \(Qf\) is left \(U\)-invariant (step 2), so \(Qf(xumk)=Qf(xmk)\); with
   \(\eta_s(xm)=\eta_s(x)\eta_s(m)\) this gives
   \[
     \mathrm{slice}_{umk}(Qf)(x)=\eta_s(m)\,\mathrm{slice}_k(Qf)(xm).
   \]
   So the slice of \(Qf\) at \(g\) is \(\eta_s(m)\) times the right translate by \(m\) of its
   slice at \(k\). `leviProduct π` is a complex subspace stable under right translation by
   \(M\), because every `(π i).space` is stable under right translation, so it contains the
   slice at \(g\). Every iterated derivative \(R(D)f\) again lies in
   \(I(\tilde\pi,\tilde s)_K\), and \(R(D)Qf=QR(D)f\) by step 1. Applying steps 2 and 3 to
   these derivatives proves the first two conclusions.
4. *Surjectivity.* Write \(\mathrm{PS}_{i,K}\) for the \(K\)-finite vectors of
   `principalSeries F N_i (χ i)`, \(V\) for the span of the functions
   \(m\mapsto\prod_i\varphi_i(m_i)\) on \(M\) with \(\varphi_i\in\mathrm{PS}_{i,K}\), and
   \(V_\pi\) for the span of the products of vectors of the \((\pi_i)_K\). Put
   \(T\varphi(x)=\Lambda\bigl((R(x)\varphi)|_{K_M}\bigr)\) for smooth \(\varphi\) on \(M\).
   It commutes with right translation by \(K_M\), it is \(\prod_iT_i\varphi_i\) on a product,
   so it maps \(V\) onto \(V_\pi\) by hypothesis 5, and by step 3
   \(\mathrm{slice}_k(Qh)=T\,\mathrm{slice}_k(h)\) for \(h\in I(\tilde\pi,\tilde s)_K\).

   *The compact picture of \(f\).* Let \(f\in I(\pi,s)_K\). Its right \(K\)-translates span
   a finite-dimensional space \(E\) with a basis \(f_1,\dots,f_d\), and
   \(R(k)f=\sum_ja_j(k)f_j\). Choose \(g_1,\dots,g_d\in G\) such that
   \(h\mapsto(h(g_l))_l\) is injective on \(E\). Then \((a_j(k))_j\) is the unique solution
   of \(f(g_lk)=\sum_ja_j(k)f_j(g_l)\), so every \(a_j\) is smooth. Put
   \(\Psi(k)=\mathrm{slice}_k(f)\). Since \(\mathrm{slice}_k(f)=\mathrm{slice}_1(R(k)f)\),
   \(\Psi(k)=\sum_ja_j(k)\,\mathrm{slice}_1(f_j)\), so \(\Psi\) is a smooth map into the
   finite-dimensional space \(W\) spanned by the \(\mathrm{slice}_1(f_j)\). This is the
   evaluation argument of Wallach §5.2.2. Because \(\eta_s=1\) on \(K_M\),
   \(\Psi(yk)=R(y)\Psi(k)\) and \(R(y)\,\mathrm{slice}_1(h)=\mathrm{slice}_1(R(y)h)\) for
   \(y\in K_M\). So \(\Psi\) lies in the representation of \(K\) induced from \(K_M\), and
   \(W\) is a \(K_M\)-stable subspace of `leviProduct π`. Hence \(W\subseteq V_\pi\) by the
   remark after this list. Moreover \(k\mapsto\Psi(kk_0)\) is the map \(\Psi\) of
   \(R(k_0)f\). By step 3, \(f(umk)=\eta_s(m)\Psi(k)(m)\).

   *The lift.* Choose preimages in \(V\) of a basis of \(W\). Their \(K_M\)-translates span a
   finite-dimensional \(K_M\)-stable \(W'\subseteq V\) with \(T(W')\supseteq W\). Choose a
   linear section \(S_0:W\to W'\) of \(T\). Right translation is continuous on the
   finite-dimensional spaces \(W,W'\) of smooth functions, so the Haar average
   \(S=\int_{K_M}R(y)S_0R(y)^{-1}\,dy\) is defined. It is a \(K_M\)-equivariant linear map
   with \(TS=\mathrm{id}_W\). Put \(\Psi'=S\circ\Psi\), a smooth map into \(W'\) with
   \(\Psi'(yk)=R(y)\Psi'(k)\), and define \(f'(umk)=\eta_s(m)\Psi'(k)(m)\). This is well
   defined: \(umk=u'm'k'\) forces \(k'=yk\) and \(m'=my^{-1}\) with \(y\in P\cap K=K_M\), and
   \(\eta_s(y)=1\). It is smooth: the Iwasawa decomposition \(g=nak\) with \(n\in U_0\) (the
   upper unipotent group), \(a\) positive diagonal and \(k\in K\) depends smoothly on \(g\)
   (Gram–Schmidt). Write \(n=un_M\) with \(n_M\in U_0\cap M\). Then
   \(f'(g)=\eta_s(a)\sum_l\psi_l(k)w_l(n_Ma)\) for a basis \((w_l)\) of \(W'\), which
   consists of smooth functions, and the smooth coordinates \(\psi_l\) of \(\Psi'\).
   - Every vector of \(V\) satisfies \(\varphi(tn_Mx)=\prod_i\kappa_i(t_i)\,\varphi(x)\) for
     \(t\) diagonal and \(n_M\in U_0\cap M\). Here \(t_i\) is the diagonal of block \(i\) of
     \(t\) and \(\kappa_i\) is `principalSeriesCharacter F N_i (χ i)`. With the identity of half sums in step 3, this gives
     \(f'(tng)=\tilde\chi(t)\,\tilde\eta_{\tilde s}(t)\,f'(g)\) for \(n\in U_0\). Here
     \(\tilde\chi(t)=\prod_p\chi_p(t_p)\), with \(\chi_p\) the character at coordinate
     \(p\), and \(\tilde\eta_{\tilde s}\) is `inducingCharacter` of the singleton shape at
     \(\tilde s\).
   - Right derivatives commute with left translations, so every \(R(D)f'\) has the same
     left covariance. Hence \(R(D)f'\) is left invariant under the unipotent radical of the
     Borel subgroup, and its singleton slice at \(g\) is \(t\mapsto\tilde\chi(t)R(D)f'(g)\),
     which lies in `leviProduct` of \(\tilde\pi\) by hypothesis 6.
   - The function \(f'\) is right \(K\)-finite, because \(R(k_0)f'\) is the lift of
     \(R(k_0)f\in E\) and the lift is linear on \(E\).

   So \(f'\in I(\tilde\pi,\tilde s)_K\). Its slice at \(k\) is \(\Psi'(k)\), so
   \(\mathrm{slice}_k(Qf')=TS\Psi(k)=\Psi(k)=\mathrm{slice}_k(f)\). Both \(Qf'\) and \(f\)
   are left \(U\)-invariant, so by the identity of step 3 their slices agree at every \(g\).
   Evaluating at \(1\) gives \(Qf'=f\).

The \(K\)-finite vectors of an algebraic tensor product of representations of a product of
groups are the tensor products of \(K\)-finite vectors, which is how slices of \(K\)-finite
functions of \(I(\pi,s)\) land in \(\bigotimes_i(\pi_i)_K\) in step 4.

## `InducedDistributionQuotient`

This proposition is the conjunction of `InducedDistributionQuotientFor ℝ` and
`InducedDistributionQuotientFor ℂ`.
