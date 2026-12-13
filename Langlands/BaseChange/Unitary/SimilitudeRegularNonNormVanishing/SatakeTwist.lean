import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.NormCharacters
import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.SingletonSatake
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm

/-! # The norm character action on a spherical norm pair -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

private def characterDifference (ω : D.base.G →* ℂˣ)
    (hω : ∀ k ∈ D.base.K.subgroup, ω k = 1) (f : SchwartzBruhat D.base.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup) :
    SchwartzBruhat D.base.G :=
  ⟨fun x => f x * ((ω x : ℂ) - 1),
    isLocallyConstant_of_mul_right_invariant _ D.base.K.openSubgroup.isOpen _ (fun x k hk => by
      rw [hf.2 ⟨k, hk⟩ x, map_mul, hω k hk, mul_one]),
    f.hasCompactSupport.mul_right⟩

private theorem characterDifference_mem_biInvariant (ω : D.base.G →* ℂˣ)
    (hω : ∀ k ∈ D.base.K.subgroup, ω k = 1) (f : SchwartzBruhat D.base.G)
    (hf : f ∈ Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup) :
    D.characterDifference ω hω f hf ∈
      Hecke.TestFunction.biInvariant D.base.K.subgroup D.base.K.subgroup := by
  constructor
  · intro k x
    change f (k.val * x) * ((ω (k.val * x) : ℂ) - 1) = f x * ((ω x : ℂ) - 1)
    rw [hf.1 k x, map_mul, hω k k.property, one_mul]
  · intro k x
    change f (x * k.val) * ((ω (x * k.val) : ℂ) - 1) = f x * ((ω x : ℂ) - 1)
    rw [hf.2 k x, map_mul, hω k k.property, mul_one]

set_option maxHeartbeats 1500000 in
/-- Satake pullback along the torus norm is invariant under twisting by a norm-trivial
cocentre character. Singleton Satake injectivity gives the pointwise identity. -/
theorem normTrivialCharacter_mul_of_isNormPair
    (hSatake : ProductSatakeInjectivity D.singletonSatakeChart)
    {f : SchwartzBruhat D.base.G} {φ : SchwartzBruhat D.upper.G} (hfφ : IsNormPair D f φ)
    (χ : D.base.cocentre →* ℂˣ) (hχ : D.IsNormTrivialCharacter χ) :
    ∀ x : D.base.G, (χ (D.base.cocentreProjection x) : ℂ) * f x = f x := by
  let chart := D.singletonSatakeChart
  let ω := χ.comp D.base.cocentreProjection
  have hωK (k : D.base.G) (hk : k ∈ D.base.K.subgroup) : ω k = 1 :=
    D.normTrivialCharacter_apply_K hχ hk
  let ωT := ω.comp D.base.T.subtype
  have hωN (u : D.base.N) : ω u.val = 1 := by
    change χ (D.base.cocentreProjection u.val) = 1
    rw [D.base.cocentreProjection_eq_one_of_mem_N u.property, map_one]
  let g := D.characterDifference ω hωK f hfφ.1
  have hg := D.characterDifference_mem_biInvariant ω hωK f hfφ.1
  let F' : SchwartzBruhat chart.P₀ := SchwartzBruhat.piTensor (fun _ : Unit => f)
  let G' : SchwartzBruhat chart.P₀ := SchwartzBruhat.piTensor (fun _ : Unit => g)
  have hF' := D.piTensor_singleton_mem_biInvariant hfφ.1
  have hG' := D.piTensor_singleton_mem_biInvariant hg
  let restrict := D.singletonTorusCharacter
  let ψ : chart.T₀ →* ℂˣ := ωT.comp (Pi.evalMonoidHom (fun _ : Unit => D.base.T) ())
  have hψ (t : chart.T₀) (ht : chart.torusι₀ t ∈ chart.K₀) : ψ t = 1 :=
    hωK (t ()).val (ht () trivial)
  have hcoeff (t : chart.T₀) :
      chart.satakeCoefficient₀ G' t = chart.satakeCoefficient₀ F' t * ((ψ t : ℂ) - 1) := by
    have hpoint (u : chart.N₀) :
        G' (chart.torusι₀ t * chart.radicalι₀ u) =
          F' (chart.torusι₀ t * chart.radicalι₀ u) * ((ψ t : ℂ) - 1) := by
      simp only [G', F', SchwartzBruhat.piTensor_apply, Fintype.prod_unique]
      change f ((t ()).val * (u ()).val) * ((ω ((t ()).val * (u ()).val) : ℂ) - 1) =
        f ((t ()).val * (u ()).val) * ((ωT (t ()) : ℂ) - 1)
      rw [map_mul, hωN (u ()), mul_one]
      rfl
    unfold SimilitudeChartDatum.satakeCoefficient₀
    simp_rw [hpoint, integral_mul_const]
    ring
  have hzero : ∀ ξ : chart.UnramifiedProductCharacter, chart.satakeTransform₀ G' ξ.val = 0 := by
    intro ξ
    let ξ' : chart.UnramifiedProductCharacter := ⟨ξ.val * ψ, fun t ht => by
      rw [MonoidHom.mul_apply, ξ.property t ht, hψ t ht, mul_one]⟩
    have hdiff : chart.satakeTransform₀ G' ξ.val =
        chart.satakeTransform₀ F' ξ'.val - chart.satakeTransform₀ F' ξ.val := by
      unfold SimilitudeChartDatum.satakeTransform₀
      rw [← integral_sub (chart.integrable_satakeCoefficient₀_mul hF' ξ'.val ξ'.property)
        (chart.integrable_satakeCoefficient₀_mul hF' ξ.val ξ.property)]
      congr 1
      funext t
      rw [hcoeff]
      change _ = _ * (↑((ξ.val * ψ) t) : ℂ) - _
      rw [MonoidHom.mul_apply, Units.val_mul]
      ring
    have hfac : restrict ξ'.val = restrict ξ.val * ωT := by
      apply MonoidHom.ext
      intro t
      rfl
    let η : D.base.UnramifiedCharacter :=
      ⟨restrict ξ.val, D.unramified_factorCharacter_singleton ξ⟩
    let η' : D.base.UnramifiedCharacter :=
      ⟨restrict ξ'.val, D.unramified_factorCharacter_singleton ξ'⟩
    have heq : η'.val.comp D.torusNorm = η.val.comp D.torusNorm := by
      apply MonoidHom.ext
      intro t
      change restrict ξ'.val (D.torusNorm t) = restrict ξ.val (D.torusNorm t)
      rw [hfac, MonoidHom.mul_apply, show ωT (D.torusNorm t) = 1 from
        hχ _ (D.isCocentreNorm_of_torusNorm t), mul_one]
    rw [hdiff, show chart.satakeTransform₀ F' ξ'.val = D.base.satakeTransform f η'.val from
      D.satakeTransform₀_piTensor_singleton f ξ'.val,
      show chart.satakeTransform₀ F' ξ.val = D.base.satakeTransform f η.val from
        D.satakeTransform₀_piTensor_singleton f ξ.val,
      hfφ.2.2 η', hfφ.2.2 η, heq, sub_self]
  have hG'0 : G' = 0 := hSatake G' hG' hzero
  intro x
  have hx := congrArg (fun u : SchwartzBruhat chart.P₀ => u (fun _ => x)) hG'0
  change G' (fun _ => x) = 0 at hx
  simp only [G', SchwartzBruhat.piTensor_apply, Fintype.prod_unique] at hx
  change f x * ((ω x : ℂ) - 1) = 0 at hx
  rw [mul_sub, mul_one, sub_eq_zero, mul_comm] at hx
  exact hx

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
