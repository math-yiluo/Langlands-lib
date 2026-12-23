# The local maps of Proposition 3.1 with a central character

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
On p. 28 Arthur introduces \(I_{ac}(M_v,\zeta_v)\) as a variant of
\(I(M_v,\zeta_v)\), given by the orbital integrals of the space
\(\mathcal H_{ac}(M_v,\zeta_v)\). In the proof of Proposition 3.1(a)
(pp. 32–33) he uses a finite partition of unity to build a function
\(c\varepsilon_M(f_v)\) in \(I(M_v,\zeta_v)\) from local data. He then
subtracts an almost compact correction to obtain
\(\varepsilon_M(f_v)\in I_{ac}(M_v,\zeta_v)\). The cuspidality argument
is on p. 34. \(I(M_v,\zeta_v)\) is given by the orbital integrals of the
Hecke algebra of \(\zeta_v^{-1}\)-equivariant functions of *A stable trace
formula I*, §1, pp. 13–14 (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`). At a
\(p\)-adic place these are the functions that are bi-invariant under an
open compact subgroup and compactly supported modulo \(Z_v\).

This module carries out that construction with the central character, in
the height-chart model of
`Langlands.Stabilization.Geometric.LocalCentralRepresentatives`.
`Langlands.Stabilization.Geometric.LocalAlmostEpsilon` has the version
without equivariance, with values in `O.almost.Q`. Here the values lie in
`(centralTests O Z ζ).Q`, the model of \(I_{ac}(M_v,\zeta_v)\).

## Setting

`M` is a Hausdorff, locally compact, totally disconnected group, and
`D : HeightChart M B` is a height chart with
`D.height g = D.origin + D.linear g`. `Z : Subgroup M` and
`ζ : Z →* Circle` are the central data. `IsEquivariant Z ζ f` means
\(f(zx)=\zeta(z)^{-1}f(x)\). `centralAc D Z ζ` is the space of
`ζ⁻¹`-equivariant almost compact tests, and `O : OrbitalChart D ι` is an
orbital chart. `ι` carries an operation `[SMul Z ι]`, the central
translation \(\gamma\mapsto z\gamma\) of classes. No group-action axioms
are needed.

## Definitions

- `centralCompact D Z ζ` is the submodule of `D.ac` of tests `φ` that
  are `ζ⁻¹`-equivariant and satisfy `HasCompactSupportModulo Z φ`:
  their closed support lies in `Z C` for a compact `C`
  (`mem_centralCompact`). It lies in `centralAc D Z ζ`
  (`centralCompact_le_centralAc`). This is the model of the \(p\)-adic
  Hecke algebra \(\mathcal H(M_v,\zeta_v)\). Membership in `D.ac` already
  includes uniform smoothness and compact support on every height fibre.
  When the height is proper on `Z`, compact support on the fibres follows
  from compact support modulo `Z` (`exists_mem_centralCompact` below).
- `centralCompactTests O Z ζ S`, for `S : Set ι`, is the `Tests`
  structure on `centralCompact D Z ζ` with index type `S`. Its orbital
  value at `j ∈ S` is the almost compact orbital value
  `O.almost.orbital j`. Its quotient is the model of
  \(I(M_v,\zeta_v)\), read at the classes in `S`.
- `IsCentralTranslation O Z ζ` says that for every
  `ζ⁻¹`-equivariant almost compact test `φ`, every `z ∈ Z` and every
  class `i`, the orbital value of `φ` at `z • i` is `ζ(z)⁻¹` times its
  value at `i`. For orbital integrals and a central `z` this is
  \(I_M(z\gamma,\varphi)=\zeta(z)^{-1}I_M(\gamma,\varphi)\): the class of
  \(z\gamma\) is \(z\) times the class of \(\gamma\), and
  \(\varphi(zx)=\zeta(z)^{-1}\varphi(x)\). An orbital chart records no
  such relation, so the module takes it as a hypothesis.
- `centralCompactToCentral O hZ hS` is the linear map
  `(centralCompactTests O Z ζ S).Q → (centralTests O Z ζ).Q` induced by
  the inclusion. It is defined when `hZ : IsCentralTranslation O Z ζ`
  holds and `hS` says that every class is `z • j` for some `z ∈ Z` and
  `j ∈ S`.
- `acCutLinear D b` is multiplication of almost compact tests by a
  function `b` of the height, as a linear map. It is `acCut D b` of
  `LocalHeightRepresentatives` (`acCutLinear_apply`).
- `centralCut D Z ζ y` multiplies an equivariant almost compact test by
  the indicator of the heights `b` with `b + D.linear z = y` for some
  `z ∈ Z`, that is `centralSaturation D Z id {y}`. Its values lie in
  `centralCompact D Z ζ` (`acCut_mem_centralCompact` below), and
  `centralCut_apply` identifies the underlying test with `acCut`.
- `centralComponent O S y` is the induced linear map
  `(centralTests O Z ζ).Q → (centralCompactTests O Z ζ S).Q`. It is
  the equivariant analogue of the height slice `O.component y`: the
  slice at a single height is not equivariant, so the cut is taken along
  the whole `Z`-orbit of heights.

## Results

- `finite_height_image`: the image of a compact set under the height is
  finite.
- `mem_ac_of_hasCompactSupportModulo D hZ hK hf`. Here `hZ` says that,
  for every `y`, the set of `z ∈ Z` with `D.linear z = y` is compact.
  If `f` is bi-invariant under a compact open subgroup and
  `HasCompactSupportModulo Z f` holds, then `f ∈ D.ac`. Proof: if
  `tsupport f ⊆ Z C` with `C` compact, the part of `Z C` at height `y`
  lies in `E C`, where `E` is the finite union over the heights `b` of
  `C` of the compact sets `{z ∈ Z : D.linear z = y - b}`.
- `exists_mem_centralCompact`: under the same hypothesis `hZ`, every
  uniformly smooth `ζ⁻¹`-equivariant function with compact support modulo
  `Z` is an element of `centralCompact D Z ζ`. So under `hZ`,
  `centralCompact D Z ζ` is exactly the space of these functions, Arthur's
  \(\mathcal H(M_v,\zeta_v)\). In Arthur's setting \(Z_v\) is the group of
  points of a central torus. The kernel of the height on \(Z_v\) is then
  its maximal compact subgroup, so each fibre is a coset of a compact
  group. This is the reason for `hZ`. It is not formalized here.
- `acCut_mem_centralCompact`: the cut of an equivariant almost compact
  test to the heights of one `Z`-orbit is equivariant and has compact
  support modulo `Z`. If `g` lies in its support and
  `D.height g + D.linear z = y`, then `z g` lies in the compact set
  `tsupport φ ∩ D.height ⁻¹' {y}` (`isCompact_tsupport_inter_heightFibre`).
  Hence `g ∈ Z (tsupport φ ∩ D.height ⁻¹' {y})`.
- `eval_smul hZ z i x`: the value of a class `x` of
  `(centralTests O Z ζ).Q` at `z • i` is `ζ(z)⁻¹` times its value at
  `i`.
- `eval_eq_of_forall_mem hZ hS hψ hx`: if `ψ : ι → ℂ` satisfies
  `ψ (z • i) = ζ(z)⁻¹ ψ i`, and a class agrees with `ψ` at every class
  in `S`, then it agrees with `ψ` at every class.
- `eval_centralCompactToCentral`: `centralCompactToCentral` preserves the
  values at the classes in `S`. `centralCompactToCentral_injective`: it
  is injective. So `(centralCompactTests O Z ζ S).Q` is identified with
  its image, the classes of tests with compact support modulo `Z`.
- `almost_orbital_acCut`: multiplying by a function `b` of the height
  multiplies the almost compact orbital value at `i` by `b (O.ht i)`.
- `eval_centralComponent`: the value of `centralComponent O S y x` at
  `j ∈ S` is the value of `x` at `j` times the indicator of
  `centralSaturation D Z id {y}` at `O.ht j`.
- `eventually_eval_centralComponent`: suppose `p : S → Y` is the class
  map and the heights factor as `O.ht j = hY (p j)` with `hY` locally
  constant. Then near every class `c`, the values of
  `centralComponent O S (hY c) x` agree with those of `x`.

### The construction

`centralEpsilon_construction` assumes:

- `hZ : IsCentralTranslation O Z ζ`, and `hS`: every class is a central
  translate of a class in `S`;
- `P : OrbitalSpace (centralCompactTests O Z ζ S) p`, a presentation
  of the quotient by Schwartz–Bruhat functions on a totally disconnected
  space over `Y`, as in `Langlands.Stabilization.Geometric.LocalEpsilon`.
  It plays the role of Arthur's partition of unity, and it is a
  hypothesis;
- the heights factor through a locally constant `hY` on `Y` (`hloc`,
  `hht`);
- finite-dimensional local tests `hfin` and germ maps `hg` at every
  class, for `centralCompactTests O Z ζ S`;
- `Φ : H →ₗ[ℂ] (ι → ℂ)`, the regular difference
  \(I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)\) (or its stable and
  endoscopic analogues), with `hΦ`:
  `Φ f (z • i) = ζ(z)⁻¹ Φ f i`;
- `κ : H →ₗ[ℂ] (centralTests O Z ζ).Q`, the almost compact correction
  \(c^{\mathcal E}_M(f_v)-c_M(f_v)\), now an equivariant class;
- the germ expansions (3.4)/(3.7) as `expansion`, at the classes in
  `S`, with the singular differences `δ c f` on the local duals;
- `bounded`: at the classes in `S`, the values of `Φ f` plus those of
  `κ f` are supported over a compact set of classes.

The conclusions are:

1. There is exactly one linear map
   `ε : H →ₗ[ℂ] (centralTests O Z ζ).Q` whose values are `Φ f` at
   *every* class of `ι`. This is \(\varepsilon_M\) of Proposition 3.1
   with values in \(I_{ac}(M_v,\zeta_v)\), the identity of (3.1), (3.2)
   or (3.2′) at regular arguments.
2. For every such `ε`, `ε f + κ f` lies in the image of
   `centralCompactToCentral O hZ hS`. That image consists of the classes
   of tests with compact support modulo `Z`, so this sum is in the model
   of \(I(M_v,\zeta_v)\), as \(c\varepsilon_M(f_v)\) is on pp. 32–33.
3. For every class `c` and every element `τ` of the local dual at `c`,
   `τ` takes the value `δ c f τ` at `centralComponent O S (hY c) (ε f)`.
   So the singular values of \(\varepsilon_M(f_v)\) are the singular
   differences.

Proof: `epsilon_construction` of `LocalEpsilon` is applied to
`centralCompactTests O Z ζ S`, with the values of `Φ` and of `κ`
restricted to `S`. Near each class, `κ f` is represented by
`centralComponent O S (hY c) (κ f)`. The resulting class `cε f` has
values `Φ f + κ f` on `S`, and so does `centralCompactToCentral (cε f)`.
This class and the function `Φ f + κ f` both transform by `ζ⁻¹`
(`eval_smul`, `hΦ`), so `eval_eq_of_forall_mem` extends the equality to
all classes. Then `ε f = centralCompactToCentral (cε f) - κ f` has the
values `Φ f` everywhere. Uniqueness and conclusion 2 follow from
`orbitalQuotient`, which separates classes by their values.

### Cuspidality

`IsCentralCuspidalOn O S hY Ind x` says that, for every class `c`, the
central component `centralComponent O S (hY c) x` vanishes at every
element of a chosen set `Ind c` of the local dual at `c`. With `Ind c`
the elements induced from proper Levi subgroups, this is Arthur's
cuspidality condition (p. 29). `isCentralCuspidalOn_of_descent` is the
argument of p. 34, as in `isCuspidalOn_of_descent` of
`LocalAlmostEpsilon`. Suppose the singular values are given by `δ · f`,
and at every chosen element the singular difference is a finite sum
\(\sum_L d(L)\bigl(I^{\mathcal E}(L)-I(L)\bigr)\). Suppose further that
the coefficient of the top index vanishes and the two terms agree at
every other index. Then `x` is cuspidal on `Ind`.

## Scope

The following are hypotheses of the theorems and are not proved here:
`IsCentralTranslation`, the presentation `P`, the germ expansions, the
finiteness of germs, the bound `bounded`, the equivariance `hΦ` of the
regular difference, and the inputs of the descent argument. The
properness `hZ` of `mem_ac_of_hasCompactSupportModulo` is a hypothesis
on the height chart and `Z`. A natural choice of `S` is the set of
classes whose heights lie in a set of representatives of `B` modulo the
heights of `Z`. Then `hS` holds when `O.ht (z • i) = O.ht i + D.linear z`
and `Z` acts on `ι` as a group. The module does not prove this.
