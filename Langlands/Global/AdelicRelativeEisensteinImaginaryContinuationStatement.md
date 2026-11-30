# Imaginary-axis continuation of relative Eisenstein series

The module `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement` states one
proposition, `RelativeEisensteinImaginaryContinuationStatement`. It proves nothing. It describes
relative Eisenstein series of square-integrable forms between nested standard parabolics:
they continue meromorphically, are holomorphic on a domain containing the imaginary axis, and
take automorphic values there. The module
`Langlands.Global.AdelicFullSourceBruhatContinuationReduction` uses the proposition as a premise.

## Data

The proposition is quantified over the following data.

- A number field \(F\) and a group scheme \(G\) over \(F\) whose structure morphism is affine
  and locally of finite type and whose total space is affine.
- A standard parabolic family `fam` of \(G\) (it carries the connected reductivity of \(G\))
  and two standard indices \(L\le J\), with standard parabolics \(P_L\subseteq P_J\), Levi
  subgroups \(M_L\), \(M_J\) and unipotent radicals \(U_L\), \(U_J\).
- `t : NestedLeviParabolic fam L J`: a parabolic subgroup of \(M_J\) whose pullback along the
  Levi projection \(P_J\to M_J\) is \(P_L\). This presentation defines the relative cosets
  `t.RelativeCosets`, which are the cosets \(P_L(F)\backslash P_J(F)\) of rational points.
- A subgroup \(K\) of \(G(\mathbb A)\) with the Iwasawa property for \(P_L\) (`hKL`) and for
  the minimal standard parabolic. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\), and
  its inverse image in \(M_{L'}(\mathbb A)\) is a maximal compact subgroup for every standard
  index \(L'\). These hypotheses do not ask that \(K\), or its inverse image in
  \(M_J(\mathbb A)\), be in good position with respect to a minimal Levi subgroup. The cited
  sources assume good position; the section on the mathematical content explains the change of
  compact subgroup that bridges the two settings.
- A matrix representation `rho` of \(G\) that is a closed embedding, and smoothness `hsmooth`
  of \(G\) of some relative dimension. These two, with the differential commutator data that
  smoothness gives, define automorphic forms on \(G\).
- A square-integrable induced form \(\psi\) on \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\)
  (`IsSquareIntegrableInducedForm` for \(K\), `rho`, `hsmooth` and the radical and Levi of
  \(P_L\)), that is, an element of the space \(\mathcal A^2_{P_L}\).

## Conclusion

For \(\mu\in X^*(P_L)\otimes\mathbb C\) write \(\psi_\mu(g)=\psi(g)\,e^{\langle\mu,
H_{P_L}(g)\rangle}\) (`hKL.parameterTwist ψ μ`), with the Iwasawa height \(H_{P_L}\) of \(K\),
and
\[
  E^{P_J}_{P_L}(\psi,\mu)(g)=\sum_{\gamma\in P_L(F)\backslash P_J(F)}\psi_\mu(\gamma g)
\]
(`t.relativeEisensteinSeries`, an unconditional sum of a family indexed by `t.RelativeCosets`).
The proposition asserts a function \(E\) from \(X^*(P_L)\otimes\mathbb C\) to functions on
\(G(\mathbb A)\) and a set \(D\) of parameters such that:

1. \(D\) contains every imaginary parameter (`Set.range (imaginaryParameter F (fam.P L))`);
2. for every \(g\in G(\mathbb A)\) the function \(\mu\mapsto E(\mu)(g)\) is meromorphic in
   linear coordinates with domain of holomorphy \(D\) (`IsMeromorphicInCoordinatesOn`);
3. there is a real number \(R\) with the following property. Let \(\mu\) be a parameter whose
   image under `intrinsicNestedParameterEquiv` is \(R\)-regular, where that image is the
   parameter of the intrinsic parabolic \(P_L\cap M_J\) of \(M_J\) and regularity is
   `ParabolicRootPresentation.IsRegularParameter` for the intrinsic root presentation of
   \(P_L\cap M_J\) in \(M_J\). Then the family
   \(\gamma\mapsto\psi_\mu(\gamma g)\) is summable at every \(g\)
   (`t.HasSummableRelativeSeries`), and \(E(\mu)=E^{P_J}_{P_L}(\psi,\mu)\);
4. for every imaginary parameter \(\mu\), \(E(\mu)\) is automorphic on
   \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) for \(K_\infty=K\cap G(\mathbb A_\infty)\)
   and `rho` (`fam.IsAutomorphicOn … J`).

The intrinsic root presentation of \(P_L\cap M_J\) is the one that the intrinsic standard
family `fam.intrinsicStandardFamily J` of \(M_J\) gives for the index
`fam.intrinsicStandardIndex J L hLJ`, with the split component of that index and the maximal
split torus of `fam`. A parameter is \(R\)-regular for it when the presentation's positive
definite form, applied to the real part of the parameter (restricted to the split component)
and to a root of the split component in the unipotent radical of \(P_L\cap M_J\), exceeds \(R\)
for every such root. Only the roots of \(U_L\cap M_J\) are tested. The roots of \(U_J\) are not,
because the series runs over \(P_L(F)\backslash P_J(F)\) and its convergence does not depend
on them.

## Mathematical content

The following explains the mathematical origin of the proposition. It is explanatory and not
proved here.

**Reduction to the Levi \(M_J\).** The map
\(P_L(F)\backslash P_J(F)\to(P_L\cap M_J)(F)\backslash M_J(F)\) is a bijection. The relative
series is left invariant under \(U_J(\mathbb A)\), and \(K\) has the Iwasawa property for
\(P_J\) (it has it for the minimal standard parabolic). Every \(g\in G(\mathbb A)\) is
therefore \(u\,m\,k\) with \(u\in U_J(\mathbb A)\), \(m\in M_J(\mathbb A)\), \(k\in K\), and a
left \(U_J(\mathbb A)\)-invariant function on \(G(\mathbb A)\) is determined by its normalized
Levi slices. For a point \(x\) of the relative split coordinates of \(M_J\) and \(k\in K\), the
slice `normalizedRelativeLeviSlice x k f` is the function
\[
  m\longmapsto\delta_{P_J}^{-1/2}(a_x m)\,f(a_x\,m\,k)\qquad(m\in M_J(\mathbb A)),
\]
where \(a_x\) is the point of the positive split component of \(M_J\) with coordinates \(x\).
For \(x=0\) this is Delorme's slice \(\varphi^{k,M_Q}\) of (3.5). The Library theorem
`StandardParabolicFamily.intrinsicRelativeEisensteinSeries` (module
`Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries`) states that the slice of the
relative series of \(\psi_\mu\) equals \(c_x(\mu)\,E_{P_L\cap M_J}(\psi^{x,k},\mu')\), where:

- \(\psi^{x,k}\) is the slice of \(\psi\);
- \(\mu'\) is `intrinsicNestedParameterEquiv μ`, a linear equivalence of parameter spaces;
- \(E_{P_L\cap M_J}\) is the Eisenstein series of \(M_J\) for the intrinsic parabolic, built
  with the compact \(K_M\), the inverse image of \(K\) in \(M_J(\mathbb A)\);
- \(c_x(\mu)\) is the character power `parameterPower` of \(\mu\) at the lift
  `liftedRelativeSplitPoint` of \(a_x\), an entire function of \(\mu\).

This identity is Delorme's characterization (4.1) of \(E^Q_P\) by its slices, with the extra
factor \(c_x(\mu)\) coming from the split translation.

**A fixed finite family of profiles.** By `StandardParabolicFamily.nestedLeviInducingProfiles`
(module `Langlands.Global.AdelicNestedLeviInducingProfiles`), the \(K\)-finiteness of \(\psi\)
gives two finite families. The first consists of square-integrable induced forms
\(v_1,\dots,v_r\) of \(P_L\cap M_J\) for \(K_M\); the second of continuous bounded functions
\(c_1,\dots,c_r\) on \(K\). They satisfy \(\psi^{x,k}=\sum_a c_a(k)\,v_a\) for every \(x\) and
\(k\). Hence
\[
  \bigl(E^{P_J}_{P_L}(\psi,\mu)\bigr)^{x,k}=c_x(\mu)\sum_{a=1}^{r}c_a(k)\,
  E_{P_L\cap M_J}(v_a,\mu').
\]
The point \(g=u\,a_x\,m\,k\) enters only through the entire factor \(c_x(\mu)\), the scalars
\(c_a(k)\) and the evaluation point \(m\). The finitely many Eisenstein series of the \(v_a\)
have continuations with domains \(D_a\). Their preimages under the linear equivalence
\(\mu\mapsto\mu'\) are open and dense in coordinates and contain the imaginary axis when the
\(D_a\) do. So the finite intersection of these preimages is one domain \(D\) that serves every
ambient argument \(g\). The Library theorem
`StandardParabolicFamily.intrinsicRelativeEisensteinContinuation` (module
`Langlands.Global.AdelicIntrinsicRelativeEisensteinContinuation`) carries the slice identity
from a patch where the series converge to such continuations.

**The ordinary results applied to \(M_J\).** Items 1 and 2 are the meromorphic continuation of
Eisenstein series with square-integrable data (Bernstein–Lapid, Theorem 2.3) and their
holomorphy on the imaginary axis (Lapid, Proposition 6), applied to \(M_J\), its parabolic
\(P_L\cap M_J\) and the profiles \(v_a\). The convergence in item 3 is Godement's criterion for
\(M_J\), whose chamber is read in the intrinsic root presentation of \(P_L\cap M_J\). Item 4
combines this holomorphy with the automorphy of Eisenstein series at holomorphic points
(Bernstein–Lapid, Theorem 2.3 (1)) on \(M_J\). The slices are then reassembled into a function
on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\), with \(K_\infty\)-finiteness coming from the
finiteness of the family of right \(K\)-translates of \(\psi\).

**The compact subgroup.** Lapid (§2, p. 311) and Bernstein–Lapid (§2.1, p. 190) fix a maximal
compact subgroup in good position with respect to a minimal Levi subgroup. The proposition
works with the compact \(K_M\) inherited from \(K\). By hypothesis \(K_M\) is a maximal compact
subgroup of \(M_J(\mathbb A)\). It has the Iwasawa property for the minimal parabolic and hence
for every standard parabolic of the intrinsic family of \(M_J\), by the Library theorems
`StandardParabolicFamily.intrinsicLevi_isIwasawaCompact` and
`StandardParabolicFamily.NestedLeviParabolic.intrinsicPresentation_isIwasawaCompact`. It need
not be in good position.

An example: let \(J\) be the top index of split \(\mathrm{SL}_2\) over \(\mathbb Q\), so that
\(M_J=G\). Let \(t=\sqrt[3]2\), let \(u_t\) be the upper unipotent matrix with entry \(t\), and
let \(K=u_t\,\mathrm{SO}(2)\,u_t^{-1}\times\prod_p\mathrm{SL}_2(\mathbb Z_p)\). The upper Borel
subgroup still gives the Iwasawa decomposition, since \(u_t\) lies in it. The diagonal Levi
pulls \(K\) back to \(\{\pm1\}\times\prod_p\mathbb Z_p^\times\), a maximal compact subgroup.
But no maximal split torus over \(\mathbb Q\) satisfies the orthogonality condition (iii) of
Arthur (1978, §1, p. 917); the Markdown of `IntertwiningSquareIntegrableExpansionStatement`
gives the computation.

The application to \(M_J\) therefore passes through a change of compact subgroup. The Markdown
of `EisensteinAbsoluteConvergenceStatement` (module
`Langlands.Global.AdelicEisensteinConvergenceStatement`) describes it, and the Markdown of
`EisensteinImaginaryAxisHolomorphyStatement` gives its square-integrable version. Take \(K_0\)
in good position for \(M_J\) with \(K_{M,\infty}=nK_{0,\infty}n^{-1}\). Then an Eisenstein
series of \(M_J\) for \(K_M\) is a finite sum \(\sum_j e^{\langle\lambda,c_j\rangle}
E^{K_0}(\varphi_j,\lambda)(\cdot\,n)\) with coefficients entire in \(\lambda\). Each
\(\varphi_j\) is the product of \(\varphi(\cdot\,n^{-1})\) with the indicator of a left
\(P(\mathbb A_f)\)-invariant open and closed set, and is again square integrable, for
\(K_0\). Continuation, holomorphy on the imaginary axis and automorphy for \(K_0\) therefore
give the same properties for \(K_M\). Right translation by \(n\) turns
\(K_{0,\infty}\)-finiteness into \(K_{M,\infty}\)-finiteness. The quantified hypotheses of the
proposition are kept as stated; this change of compact is part of the derivation of the
proposition from the cited sources, not a hypothesis of it.

The domain \(D\) is part of the conclusion and may depend on \(\psi\). The proposition says
nothing about the location of the singularities beyond \(D\) being open and dense in
coordinates (which `IsMeromorphicInCoordinatesOn` includes). It does not say that \(E(\mu)\)
equals the defining series outside the regular region of item 3, where the unconditional sum
may fail to converge and is then zero by convention.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331. Proposition 6 (§8, p. 329): for every \(\varphi\in\mathcal A^2_P\) the
  Eisenstein series \(E_P(\cdot,\varphi,\lambda)\) is holomorphic for
  \(\lambda\in i\mathfrak a_P^*\). Here it is applied to the group \(M_J\) and its parabolic
  \(P_L\cap M_J\). The relative series \(E^Q_{Q_w}\) are the summands of Lapid's Proposition 4
  and (12). Lapid fixes a maximal compact subgroup in good position with respect to a minimal
  Levi subgroup (§2, p. 311).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal
  of the American Mathematical Society (2024), Theorem 2.3: meromorphic continuation of
  Eisenstein series induced from automorphic forms, with values in automorphic forms. The
  compact subgroup is in good position (§2.1, p. 190).
  [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
  109107. (3.5) (§3.3, p. 14) defines the slices \(\varphi^{k,M_Q}\); (4.1) (§4.1, p. 16)
  characterizes the relative Eisenstein series \(E^Q_P\) by
  \(E^Q_P(\cdot,\varphi,\lambda)^{M_Q,k}=E_{P\cap M_Q}(\cdot,\varphi^{M_Q,k},\lambda)\) and
  notes their analyticity on the imaginary axis.
- J. Arthur, *A trace formula for reductive groups I: terms associated to classes in
  \(G(\mathbb Q)\)*, Duke Mathematical Journal 45 (1978), §1, p. 917: the conditions (i)–(iii)
  defining a maximal compact subgroup in good position.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995), II.1.7 (the constant term of an Eisenstein series as a sum of
  relative Eisenstein series, for cuspidal data) and IV.1.11 (b) (holomorphy of Eisenstein
  series at parameters with zero real part, for cuspidal data).
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
