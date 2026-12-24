# Haar measures in the exponential chart of a regular centralizer (proof)

The module `Langlands.Endoscopy.LieKernel.CartanExponentialProof` proves
`Langlands.Endoscopy.LieKernel.CartanExponentialExistsStatement` (module
`Langlands.Endoscopy.LieKernel.CartanExponential`) as the theorem
`Langlands.Endoscopy.LieKernel.cartanExponentialExists`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero, `G` an affine group
scheme of finite type over `F`, and `x` a regular element of its Lie algebra. Write
`Cartan G x` for the kernel of `ad x` in the Lie algebra and `torus G x` for the
stabilizer of `x` in `G(F)`. The relation `CartanExponential G x dV dt` says that there
is an open neighbourhood `U` of `0` in `Cartan G x` on which every `V` has exactly one
Lie exponential `t` in `torus G x`, and that `dV W = dt {t | ∃ V ∈ W, t is a Lie
exponential of V}` for every open `W ⊆ U` containing `0`. The statement has three
parts:

- every Haar measure `dt` on `torus G x` has exactly one additive Haar measure `dV` on
  `Cartan G x` with `CartanExponential G x dV dt`;
- every additive Haar measure `dV` on `Cartan G x` has exactly one Haar measure `dt`
  on `torus G x` with `CartanExponential G x dV dt`;
- the relation is homogeneous: if it holds for `dV, dt`, it holds for `c • dV, c • dt`
  for every `c : ℝ≥0∞`.

This is the normalization of the measure on a Cartan subgroup by the measure on its
Lie algebra through the exponential, as in J.-L. Waldspurger, *Une formule des traces
locale pour les algèbres de Lie p-adiques* (1995), I.6(2).

## Proof

The helper lemmas are in the namespace
`Langlands.Endoscopy.LieKernel.CartanExponentialProof`.

1. `exists_small`. Inside two open neighbourhoods of `0` in a locally compact additive
   group there is a third one, `U₁ ∩ U₂ ∩ interior K` for a compact neighbourhood `K`
   of `0`, whose measure is nonzero and finite for every additive Haar measure.
2. `eq_of_smul`. If `m = c • n` and `m S = n S` for a set with `n S` nonzero and
   finite, then `c = 1`, so `m = n`.
3. `lieExponential_unique`. A rational point is determined by its matrices in all
   matrix representations (`LocalExp.rational_ext`). For a Lie exponential `g` of
   `X`, the matrix of `g` in a representation `ρ` is the sum of the exponential
   series of the differential of `ρ` at `X`. Sums in a Hausdorff space are unique
   (`HasSum.unique`), so a Lie exponential of `X` is unique.
4. `lie_top`. A basis identifies the Lie algebra, with its module topology, with
   `Fin n → F` as topological spaces. So it is Hausdorff, second countable and
   locally compact. `cartan_closed`: `Cartan G x` is the zero set of the continuous
   linear map `ad x`, hence closed. It is therefore locally compact and second
   countable. The stabilizer `torus G x` is closed in `G(F)`
   (`RationalLie.stabilizerStatement`) and inherits the same properties.
5. `of_chart`. Let `e` be a chart `SubgroupExp (Cartan G x) (torus G x)`: an
   additive-to-multiplicative map `e.f`, injective and continuous on an open subgroup
   `e.src`, whose values on `e.src` are Lie exponentials. By step 3, on `e.src` every
   `V` has the unique Lie exponential `e.f V`, and for `W ⊆ e.src` the set of Lie
   exponentials of points of `W` is `e.f '' W`. So if `dt (e.f '' A) = dV A` for every
   open `A ⊆ e.src`, then `CartanExponential G x dV dt` holds with `U = e.src`.
6. The main theorem. Regularity of `x` gives such a chart `e`. This is the private
   lemma `RationalLie.TorusChart.stabilizer_chart` of
   `Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof`, whose source is the
   centralizer of `x`, definitionally `Cartan G x`. For Haar measures `dV` and `dt`,
   `SubgroupExp.volume` gives `a > 0` with `dt (e.f '' A) = a • dV A` for every open
   `A ⊆ e.src`.
   - Existence. Given `dt`, apply this to a fixed additive Haar measure and take
     `a • addHaar`. Given `dV`, apply it to a fixed Haar measure `haar` and take
     `a⁻¹ • haar`. Step 5 gives the relation in both cases.
   - Uniqueness. If `dV` and `dV'` are both related to `dt`, with neighbourhoods `U`
     and `U'`, step 1 gives an open `W ∋ 0` inside both with `dV W` nonzero and
     finite. The relation gives `dV' W = dt (…) = dV W`. Uniqueness of additive Haar
     measures up to a scalar (`isAddLeftInvariant_eq_smul`) and step 2 give
     `dV' = dV`. In the same way, if `dt` and `dt'` are both related to `dV`, both
     give the same finite nonzero mass `dV W` to the set of exponentials of `W`.
     Uniqueness of Haar measures (`isMulLeftInvariant_eq_smul`) and step 2 give
     `dt' = dt`.
   - Homogeneity. The same neighbourhood `U` works: both sides of each mass identity
     are multiplied by `c`.
