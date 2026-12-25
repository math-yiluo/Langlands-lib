# Proof of the compact support of the stable compact weighted integrals (MW VIII.2.5)

`Langlands.Stabilization.Local.StableSystem.stableSupport` proves
`StableSystem.StableSupportStatement` of the module
`Langlands.Stabilization.Local.StableSupport`: the remark of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.5, printed
pp. 960–961 (source `moeglin-waldspurger-2016-twisted-stabilization-2`), that the
stable compact weighted integral ${}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,\cdot)$
has the compactness property VIII.1.9(2) ("Par récurrence, on voit que notre
distribution vérifie la propriété de compacité 1.9(2)"). The page `StableSupport.md`
explains the notation. The proof uses only the definitions of
`Langlands.Stabilization.Local.StableTheta` and the hypothesis of the statement, that
every row entry `cI γ G` is `SupportedOnCompact M supp`.

## Helper results

* `saturation_mono`, from the module `Langlands.Stabilization.Local.CompactWeightedProof`:
  `Ω ⊆ Ω'` implies `saturation M Ω ⊆ saturation M Ω'`.
* `StableSystem.subtract_eq`: one unfolding of the well-founded recursion,

  `S.subtract base G = base G - ∑ s : S.Proper G, S.coeff G s •
  (S.subtract base (S.child G s)).comp ((S.lift (S.child G s)).comp (S.transfer G s))`.

  `subtract` is `(measure S.dim).wf.fix (S.step base)`; after
  `WellFounded.fix_eq` the right side is `S.step base G` applied to the restricted
  recursive function, which is the displayed expression by definition (`rfl`).

## Part 1: the ordinary classes

The proof shows, by strong induction on `n` (`Nat.strong_induction_on`), that for every
node `G` with `S.dim G = n` the family `γ ↦ S.stableIntegral (cI γ) G` on `(A G).Q` is
`SupportedOnCompact M supp`. Fix such a `G` and an ordinary class `x : (A G).Q`.

* The hypothesis at `G` gives a compact `Ω₀ ⊆ X` with `cI γ G x = 0` whenever
  `supp γ` is disjoint from `saturation M Ω₀`.
* For each `p : S.Proper G`, the field `S.smaller G p` gives
  `S.dim (S.child G p) < n`, so the induction hypothesis at `S.child G p`, applied to
  the input `S.lift (S.child G p) (S.transfer G p x)`, gives a compact `Ω p` with
  `S.stableIntegral (cI γ) (S.child G p) (S.lift (S.child G p) (S.transfer G p x)) = 0`
  whenever `supp γ` is disjoint from `saturation M (Ω p)`. The family `Ω` is obtained
  with `choose`.

Put `Ω₀ ∪ ⋃ p, Ω p`; it is compact by `IsCompact.union` and `isCompact_iUnion`, since
`S.Proper G` is a `Fintype` (the instance `StableSystem.finite`). Let `supp γ` be
disjoint from its saturation. As `S.stableIntegral (cI γ) = S.subtract (cI γ)` by
definition, `subtract_eq` writes `S.stableIntegral (cI γ) G x` as

`cI γ G x - ∑ p, S.coeff G p • S.subtract (cI γ) (S.child G p)
(S.lift (S.child G p) (S.transfer G p x))`

after evaluating the linear maps (`LinearMap.sub_apply`, `LinearMap.sum_apply`,
`LinearMap.smul_apply`, `LinearMap.comp_apply`). By `saturation_mono` and
`Disjoint.mono_right`, `supp γ` is disjoint from `saturation M Ω₀` and from every
`saturation M (Ω p)`. Hence the first term vanishes, every summand vanishes
(`Finset.sum_eq_zero`, `smul_zero`), and the value is `0`.

## Part 2: the stable classes

`S.stable (cI γ) G y` is by definition
`(S.subtract (cI γ) G).comp (S.lift G) y = S.stableIntegral (cI γ) G (S.lift G y)`.
For a stable class `y : (B G).Q`, part 1 at `G`, applied to the ordinary class
`S.lift G y`, gives a compact `Ω` that serves for `y`.

## Relation to the source

The source argues by induction through the defining formula of
${}^cS^{\tilde G}_{\tilde M}(\boldsymbol\delta,f)$, the terms
${}^cS^{G'(s)}_{M}(\boldsymbol\delta,f^{G'(s)})$ for $s\neq1$ being of the same kind on
groups of smaller dimension. The Lean proof is this induction: the induction runs on
`S.dim`, the terms for `s` are evaluated at the chosen lifts
`S.lift (S.child G s) (S.transfer G s x)`, and no stability of the lower terms is used.

`stableSupport` uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
