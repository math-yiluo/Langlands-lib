# Split \(SL_2\): separating the two central unipotent translates

`SL2CentralSeparationStatement` is the first case of the coefficient
extraction in James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §9 pp. 130–131: split
$SL_2$ over a number field $F$ with trivial central data, at $V=S$, where
$S$ contains a finite place $q$. For this group the sums (9.3) and (9.4)
over central translates have two terms, $z=1$ and $z=-1$, and a trace
condition at $q$ separates them. Arthur's argument uses the linear
independence of the forms $\dot f_S\mapsto \dot f_{S,G}(z\dot\alpha_S)$ in
both $z$ and $\dot\alpha_S$; here the separation in $z$ is proved from the
support of the distributions, so only independence in $\dot\alpha_S$ at
$z=1$ is assumed. This file states the theorem and does not prove it.

## The data

`SplitSL2Data G Z ζ` records, for a global $K$-group `G`, a central torus
`Z` and a central character `ζ`:

- `single`: `G` has one component;
- `ambient`: that component is isomorphic over $F$ to
  `SpecialLinear.groupScheme (Fin 2)`, the group $SL_2$;
- `trivialTorus`: `Z` has at most one point over every $F$-scheme;
- `trivialCharacter`: `ζ` is the trivial character.

From this data:

- `localIso v i` identifies the local component at a place $v$ with $SL_2$
  over the completion $F_v$: the inverse of the localization isomorphism of
  `G`, then the base change of `ambient`, then
  `SpecialLinear.baseChangeModelIso`;
- `standard v i` composes it with the inclusion of $SL_2$ in $GL_2$, giving
  the standard two-dimensional `MatrixRepresentation`;
- `localMatrix v i x` is the matrix of a rational local point `x` in that
  representation;
- `traceSet v B` is the set of local points at $v$ whose standard trace
  lies in $B\subseteq F_v$.

## The statement

Let `T` be geometric tests at `S`, `D` a distribution basis, `C`
coefficient families, `Q` the centre of `G` with `T.space` invariant under
central translation (`hT`), $q$ a finite place in `S`, and assume that the
tests are stable under stable clopen cutoffs at $q$
(`T.StableCutoffs`). Write $\tau_y$ for translation by a class $y$ of
`Q.BoundedQuotient Z S`, and, with the empty unramified product,
$$
 E_z(f)=I^{\mathcal E}_{z,\mathrm{unip}}(f,S)-I_{z,\mathrm{unip}}(f,S),
 \qquad
 S_z(f)=S^G_{z,\mathrm{unip}}(f,S)\quad(G\text{ quasi-split}),
$$
the translated forms of `UnipotentTranslates`. The statement asserts:

1. `Q.BoundedQuotient Z S` consists of exactly two classes $1$ and
   $m\ne1$, and a representative of $m$ has matrix $-I$ at $q$ in every
   component.
2. There is a clopen $B\subseteq F_q$ with $2\in B$ and $-2\notin B$.
3. For every such $B$, `traceSet q B` is a stable clopen set at $q$
   (`Z.StableClopen`), and for every test $f$ the cutoff
   $g=\mathbf 1_{\operatorname{tr}\in B\text{ at }q}\,f$ is a test with
   support in that of $f$; if stable nullity is detected at $q$
   (`D.StableOrbitalKernels`) and $f$ is stably null, so is $g$. For every
   class $y$, every $\alpha$ in `D.Γunip` and every $\beta$ in
   `D.ΔEunip`,
   $$
    (\tau_y g)_G(\alpha)=\begin{cases}(\tau_y f)_G(\alpha)&y=1\\0&y\ne1,\end{cases}
   $$
   and the same holds for the endoscopic evaluations at $\beta$.
4. (9.3) splits: if $\sum_z E_z(f)=0$ for every admissible $f$ (the
   submodule `T.adm`), then $E_z(f)=0$ for every admissible $f$ and every
   $z$.
5. Coefficient comparison: under `C.EllipticInputs`, if the forms
   $f\mapsto f_G(\alpha)$, $\alpha$ in `C.ΓEunip`, are linearly
   independent on admissible tests, then (9.3) gives
   $a^{G,\mathcal E}_{\mathrm{ell}}(\alpha)=a^G_{\mathrm{ell}}(\alpha)$
   (`C.aEndEll α = C.aEll α`) for every $\alpha$ in `C.ΓEunip`.
6. For quasi-split `G`, and if stable nullity is detected at $q$: (9.4)
   on admissible stably null tests splits into $S_z(f)=0$ for each $z$;
   and if moreover the forms $f\mapsto f^{\mathcal E}_G(\beta)$, $\beta$
   in `C.ΔEunip \ C.Δunip`, are linearly independent on admissible stably
   null tests, then (9.4) gives $b^G_{\mathrm{ell}}(\beta)=0$
   (`C.bEll h β = 0`) for every such $\beta$.

## Why the trace separates

A point with semisimple part $1$ is unipotent in every representation, so
in the standard one $x-I$ is nilpotent and $\operatorname{tr}x=2$; its
translate by $m$ has trace $-2$. Since $B$ is clopen, the cutoff is
locally constant and only shrinks supports. The unipotent invariant forms
are supported over the identity class (`DistributionBasis.supported`),
hence on the trace fibre $2$ at $q$; the endoscopic forms in `D.ΔEunip`
are combinations of forms in the same stable part, and the forms composed
with translation by $m$ are supported on the fibre $-2$. A clopen
$B$ exists at every finite place: the ultrametric ball
$\{t:\lVert t-2\rVert<\lVert4\rVert\}$ contains $2$ and not $-2$, as in
`SL2TraceProjectionStatement`. The general localization in $z$ for tests
compact modulo the central torus is `UnipotentLocalizationStatement`.
