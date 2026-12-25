# Proof of the unshifted trace when the twist inverts the split centre

`heckeOrigin` proves [HeckeOriginStatement](HeckeOrigin.md): for a twist
acting by inversion on the canonical split centre, the height space of an
`AdelicDiscreteModel` is trivial, the joint coefficient on every displayed
pair is the unshifted virtual trace `M.value … 0`, and the fixed-radius
inputs `AtLevels` give `HeckeLevi.Cofinal`. Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1206, use both a virtual trace at frequency zero and a height
coefficient; when the height space is trivial the integral defining the
latter is an evaluation at zero, and the two agree. The proof is a formal
deduction from the lemmas of the module
`Langlands.Stabilization.Global.HeckeOrigin` and the hypotheses of the
statement; it does not follow a printed argument.

Fix the chart `C : X.TestChart D K`, the model `M`, the reference label `r`,
the spectrum `S`, the norms `N`, the coefficients `d`, the inversion
hypothesis on `canonicalSubgroup F X.G` and `M.Realizes K S N d`.

## The height space

The origin of the model acts as the twist of the chart: `M.theta z` rewrites
`M.B.θ z` as `adelicAut F D.theta z`, and `C.theta z`, read backwards,
rewrites this as `X.D.θ z`. By the hypothesis this is `z⁻¹` for `z` in the
canonical subgroup. So `HeckeOrigin.height_zero M` applies and gives
`Subsingleton M.A`, the first conjunct. The proof keeps this as a local
instance for the rest of the argument, which is what `coefficient_value`
needs.

## The comparison on a display

Fix a level `V`, a display `U : Display S d V`, a test `f : X.Level V` and
`φ : D.Test` with `φ.val = f.val`.

- **The joint coefficient.** For a pair `a` of `U`, the coefficient
  `(levi C M r).joint (joint C N U) f a` is by definition the zero-height
  coefficient of the label `heckeLabel D.smooth V (K.away V) a.val`, for the
  datum `M.B` and the proper terms `M.family.terms M.inputs r X.U.K V`,
  integrated against the test `(levi C M r).test (includeLevel f)`. The lemma
  `coefficient_value`, applied to `r`, `K`, `V`, the two components of
  `a.val`, `φ`, this integrability proof and `φ.val = f.val`, gives the
  same coefficient with the level `K.L` in place of `X.U.K`, equal to
  `M.value K V a.val.1 a.val.2 φ 0`. The label does not depend on the level
  map, so the two coefficients agree by `congrArg` of the function
  `L ↦ coefficient (label) L V M.B (M.family.terms M.inputs r L V) hf 0`
  along `C.level : K.L = X.U.K`. This is the first part of the second
  conjunct.
- **The pair trace.** Suppose `IsUnitOff K.L V φ.val`. The structure
  `HeckeLevi.PairTrace` is filled in as follows: `test` is `φ.val = f.val`,
  `good` is `U.contains`, `level` is `C.level`, `unit` is the hypothesis, the
  character of a pair `a` is its second component `a.val.2`, and `label`
  holds by `rfl`. For `joint`, the coefficient of `a` is
  `M.value K V a.val.1 a.val.2 φ 0` by the previous item, and this is
  `S.trace (S.part d V a.val.1 a.val.2) φ` by the second component of
  `M.Realizes` at `V` (which contains `ram` by `U.contains`). For `outside`,
  let `(ν, c)` be a pair that is not of the form `(a.val.1, a.val.2)`. If
  `S.part d V ν c` were nonzero, `U.complete` would put `(ν, c)` in
  `U.pairs`, and that pair itself would be such an `a`. So the part is the
  zero function. Its trace is zero, since `AdelicSpectrum.infinitesimalPart`
  of the zero function is zero and `AdelicSpectrum.trace` is a sum over
  `AdelicSpectrum.traceAt` of products with these coefficients (`simp` after
  unfolding the three definitions). Before rewriting, the goal is restated
  with the spectrum typed over `D`, which is definitionally the twist of
  `joint C N U`.

## The cofinal comparison

Let `I` satisfy `AtLevels C M r N S d I`, and let `f : X.D.space` and
`φ : D.Test` with `φ.val = f.val`. By `Filter.Frequently.mono` it is enough
to show, for each `V` with a display `U` and the fixed-radius inputs
`∀ t, 0 ≤ t → (levi C M r).AtRadius (joint C N U) t (I t)`, that every
`a : X.Level V` with `includeLevel a = f` and with unit factors outside `V`
satisfies `HeckeLevi.AtTest`. Since `(includeLevel a).val = a.val`, the
equation `includeLevel a = f` gives `φ.val = a.val`. The previous section
then supplies a `PairTrace` for `joint C N U`, `S`, `d`, `a` and `φ`, and the
constructor `HeckeLevi.AtTest.joint` with the joint `joint C N U`, the
spectrum `S`, the test `φ`, this pair trace and the fixed-radius inputs
gives `AtTest I V a d S N φ`; here `(joint C N U).norms` is `N` by
definition.
