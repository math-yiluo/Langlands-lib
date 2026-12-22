# The discrepancy of an inner twisting on all test schemes

Supporting lemmas for `Langlands.Stabilization.Elliptic.FirstObstructionStatement`
(Kottwitz 1986, §6.2). The hypothesis `RegularDatum.IsDiscrepancy σ h` is stated on
`F̄`-points; the cocycle construction needs it on `F̄ ⊗ 𝔸`-points.

- `LocalGroupIso.toFun_comp_eq_conj`: let `L` be algebraically closed, `ψ` a local isomorphism
  over `Spec L` from a smooth group to a separated one, `c` an endomorphism of `Spec L` and `u`
  an `L`-point. If `ψ_c(y) = u ψ_{id}(y) u⁻¹` for all `L`-points `y`, then
  `ψ_{a ≫ c}(w) = (a ≫ u) ψ_a(w) (a ≫ u)⁻¹` on every test scheme `a : Z ⟶ Spec L`.
  Proof: by naturality it suffices to treat the universal point of the base change of `G₀`;
  that scheme is smooth, hence reduced (`isReduced_of_smooth_over_field`), so two morphisms
  to a separated scheme over `L` agreeing on `L`-points are equal
  (`SplitExistence.ext_of_extPoints`), and on `L`-points the claim is the hypothesis.
- `RegularDatum.discrepancy_comp`: if `G` is connected reductive and `r.IsDiscrepancy σ h`, then
  on every test scheme over `F̄`,
  `ψ_{a ≫ Spec σ}(w) = (a ≫ d h) ψ_a(w) (a ≫ d h)⁻¹`. The hypothesis of the previous lemma is
  obtained from `IsDiscrepancy` at `σ⁻¹ y` and naturality of `ψ`.
