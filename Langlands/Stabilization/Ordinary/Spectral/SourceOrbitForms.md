# Central unipotent forms on the ordinary source

Arthur, *A stable trace formula III*, §5, Lemma 5.1, pp. 63–70, uses vanishing on central translates of unipotent orbital integrals to compare a finite family of orbital forms with spectral expressions on a fixed component and height (especially pp. 64–65). The construction here identifies the two local vanishing conditions of `TestRestrictions` on the nonarchimedean source tests with those from `Geometric.TranslatedUnipotent`. It supplies the central period formula used in `CentralOrbitSlice`.

## Parameters and finiteness

Let $X$ be a `SourceSpace` with identity twist over a nonarchimedean local field. Use a `Geometric.SourceHeight` $H$, in particular its stable parameter map $P$, its germ finiteness hypothesis and its locally constant height on the parameter space. The factorization of height through $P$ holds on regular points by hypothesis. Both heights are continuous for the discrete topology on the height image. Since the identity twist is geometrically inner, `TransitionDensity.dense_regular` gives equality everywhere, including at central points (`source_parameter_height`).

The fibre of the central parameter at the identity is the singleton $\{1\}$. Consequently `sourceOver X {1}` is the annihilator of the subspace vanishing on the regular germ there. The corresponding quotient is finite dimensional by $H$, so its dual, identified with the annihilator, is finite dimensional. Thus any basis $b$ of `sourceOver X {1}` has finite label type $J$ (`finite_unipotent_labels`).

## Orbital forms and their kernels

Use a `Geometric.SourceCentre` $C$ with period subgroup $Z$ and character $\zeta$, and `CentralTranslation.Measures` for **every** $z$ in `centralPoints X.G`. For $f$ in `C.compactTests`, `sourceOrbitForm` is the linear form
\[
 J_{z,j}(f)=b_j\big(T_z [f_{h(z)}]\big).
\]
Here $h$ is the source height, brackets denote the invariant class of the indicated height slice and $T_z$ is induced by $x\mapsto zx$ acting by pullback. `sourceOrbitForm_basis` rewrites this as the translated basis distribution at $z$ applied to the slice at the height of its stable parameter. The equality of heights proved above makes these slice indices identical. Applying the geometric membership criteria therefore identifies the common kernel over all $z,j$ with `C.doubleZeroTests`, and the kernel with $j$ restricted to a specified subset with `C.zeroTests`. The subset representing the parabolic labels is an input.

For $u\in Z$, pullback at $uz$ is the composite of pullback at $u$ followed by pullback at $z$. By `SourceCentre.slice_translate` the first pullback of the slice at $h(uz)$ equals $\zeta(u)^{-1}$ times the slice at $h(z)$ in the invariant quotient. Linearity yields `sourceOrbitForm_period`, namely $J_{uz,j}(f)=\zeta(u)^{-1}J_{z,j}(f)$. This argument uses the central character of the test. It gives no Fourier density for the form.
