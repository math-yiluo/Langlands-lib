# Absolute convergence from the action on local tensors

`RealizedConvergence.Statement` gives a conditional form of the
absolute convergence argument of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, X.7.3, pp. 1231–1233. It connects
the local estimates (5)–(8) to the selected terms of a normalized
adelic discrete model. The selected traces are those of X.5.1, p. 1206,
(1) and the Fourier coefficient following it, applied to the Levi as
in X.7.2, p. 1230, (3).

Let \(L\) realize the semi-finite spectrum \(P\) with coefficients
\(d_i\). For the almost compact test \(h\), use the cutoff in the proof
of the lemma of X.7.1, p. 1226. At each height \(X\), take \(b_X\) of
compact support with \(b_X(X)=1\) and form \(h_X=b_X(H)h\), where \(H\)
is the adelic height. The statement additionally assumes that every
\(b_X\) is smooth. Suppose that the resulting
compact tests have common left and right types \(T\). The index set
`CutExpansion.Rows` retains the nonzero coefficients unramified outside
\(V\) whose characters are visible on these types. All further
representation hypotheses are on these rows.

* Assume finite multiplicity for the matrix span of the left type as
  in `TypeImage` and integrability of the unmodulated weak coefficients
  of \(h\) on the core.
* `TensorAction` specifies an embedding of a tensor product over the
  displayed finite places and all infinite places into the core.
  The images of the modulated compact test operators must lie in this
  tensor subspace. On pure tensors the weak integrals at each frequency
  must agree with a scalar \(z_i\) times the action with one insertion.
  The two finite-rank operators at each place have prescribed traces.
  At finite places these are the almost compact evaluations of the
  constant term and epsilon class at the indicated phase. At infinity
  they are the functions \(a_{vi},b_{vi}\) of the frequency.
* The finite places satisfy `FiniteTraceBound.Conditions`, with the
  indicated local representations in the given sets and every height
  phase induced by a linear character of the global frequency space.
  At each infinite place the profiles are Schwartz and decay rapidly
  jointly in frequency and the local parameter \(m_{vi}\).
* Write \(w_i=d_i z_i\) and \(r_i=\sum_{v\mid\infty}|m_{vi}|\).
  The counting hypothesis `MixedSpectrum.Counted` requires finite
  sublevel sets of \(r\) and summability of
  \(\lvert w_i\rvert/(1+r_i)^k\) for some natural number \(k\).

The conclusion supplies labels \(\ell_i\) with the actual infinitesimal
and spherical characters, and uncut operators \(U_i(p)\) with
\[
 d_i\operatorname{tr}U_i(p)=g_i(p)
   = w_i\,\operatorname{row}(f,\pi,s,a,b,i,p).
\]
The mixed row is the sum of products with one epsilon insertion. Both
\(g_i\) and its inverse Fourier transform are integrable. All polynomial
moments of the absolute frequency integrals are summable over \(i\).
Each label fibre is finite. For \(j=(\nu,c^V)\) write \(L_j(h_X,p)\)
for `AdelicDiscreteModel.value` on the cut test. In the coordinates
\(\lambda_p(Y)=-2\pi i\langle Y,p\rangle\) the selected height and
frequency functions are
\[
 H_j(X)=\int e^{2\pi i\langle X,p\rangle}L_j(h_X,p)\,dp,\qquad
 \widehat H_j(p)=\int e^{-2\pi i\langle X,p\rangle}H_j(X)\,dX.
\]
Both measures are self-dual Euclidean volume. The normalized test in
`NormalizedDiscrete` carries the phase \(e^{\lambda_p(H)}\) and one
inverse central determinant \(\lvert\det(1-\theta\mid
\mathfrak a_M/\mathfrak a_{\tilde M})\rvert^{-1}\). The external
phase above is \(e^{-\lambda_p(X)}\). The conclusion gives integrability
of \(H_j\) and \(\widehat H_j=\sum_{\ell_i=j}g_i\).
`LeviPeak.Absolute` holds, and summing over labels gives the row sums
at every height, at every frequency and after frequency integration.

The implication uses the named statements for the compact image bound,
weak integration, tensor trace, modulation, compact expansion and
mixed spectral estimates. Establishing the tensor action, the counting
bound and the stated local hypotheses for any particular automorphic
data is separate from this implication.
