import Langlands.Endoscopy.Generic.UnitaryFiltration
import Langlands.Endoscopy.Generic.OrdinaryFiltrationProof
import Langlands.Endoscopy.Generic.UnitaryProjectionProof
import Langlands.Endoscopy.Generic.SignedDirectionsProof
import Langlands.Endoscopy.Generic.SignedContractionProof
import Langlands.Endoscopy.Generic.AdjointChartProof
import Langlands.Endoscopy.Generic.UnitaryActionProof

/-! # Restricting the principal cocharacter and its estimates to the unitary group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered Whittaker
open UnitaryRegular QuasiSplitUnitary TraceCartan GeneralLinear
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise
namespace UnitaryFiltration

private theorem phase {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] (β : LinearMap.BilinForm F Y)
    (x y : Y) (c t : Fˣ) (r : F) (hr : β x y = (c : F) * (r / 2)) :
    (Circle.toUnits (ψ.scale (c / Units.mk0 (2 : F) two_ne_zero)
      ((((t ^ 2)⁻¹ : Fˣ) : F) * r)))⁻¹ = inversePhase ψ β x t y := by
  rw [← map_inv, UnitaryAdditiveCharacter.scale_apply]
  change _ = Circle.toUnits (ψ.toAddChar (β (-((t ^ 2)⁻¹ • x)) y))
  rw [map_neg, LinearMap.neg_apply, AddChar.map_neg_eq_inv, Units.smul_def, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hr, Units.val_div_eq_div_val, Units.val_mk0]
  congr 3
  ring

private theorem triangular {F E : Type} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (X : Matrix (Fin n) (Fin n) E) :
    ((∀ j k, k ≤ j → X j k = 0) ↔ strictUpperProjection F E n X = X) ∧
    ((∀ j k, j < k → X j k = 0) ↔ strictUpperProjection F E n X = 0) := by
  constructor
  · constructor
    · intro h
      ext j k
      by_cases hj : j < k
      · simp [strictUpperProjection, hj]
      · simp [strictUpperProjection, hj, h j k (le_of_not_gt hj)]
    · intro h j k hj
      have he := congrArg (fun X : Matrix (Fin n) (Fin n) E => X j k) h.symm
      simpa [strictUpperProjection, not_lt.mpr hj] using he
  · constructor
    · intro h
      ext j k
      by_cases hj : j < k
      · simp [strictUpperProjection, hj, h j k hj]
      · simp [strictUpperProjection, hj]
    · intro h j k hj
      have he := congrArg (fun X : Matrix (Fin n) (Fin n) E => X j k) h
      simpa [strictUpperProjection, hj] using he

end UnitaryFiltration
open UnitaryFiltration

set_option maxHeartbeats 1600000 in
theorem unitaryFiltration : UnitaryFiltrationStatement := by
  intro F _ _ _ _ _ a _ n ψ c
  let := LocalGalois.localNormedField F
  let := LocalField.FiniteExtension.normedField F (Extension a)
  let := LocalField.FiniteExtension.normedAlgebra F (Extension a)
  let : IsModuleTopology F (Extension a) := isModuleTopologyOfFiniteDimensional
  intro G Y U χ β
  let := unitaryLinearAdjoint a (n+1)
  intro hmt e he h₁ hexp
  let E := Extension a
  let σ := conjugation a
  let := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := .of_locallyCompactSpace F
  let := LocalField.FiniteExtension.ultrametric F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let : CompleteSpace E := FiniteDimensional.complete F E
  let N := Matrix (Fin (n+1)) (Fin (n+1)) E
  let ringN : NormedRing N :=
    { (Matrix.normedAddCommGroup : NormedAddCommGroup N),
      (inferInstance : Ring N) with norm_mul_le := UltrametricMatrix.norm_mul_le }
  let _ : NormedAlgebra F N :=
    { (inferInstance : Algebra F N) with norm_smul_le := fun r B => (norm_smul r B).le }
  have : @CompleteSpace N ringN.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin (n+1) → Fin (n+1) → E))
  have : @IsUltrametricDist N ringN.toDist :=
    inferInstanceAs (IsUltrametricDist (Fin (n+1) → Fin (n+1) → E))
  have hσ : σ * σ = 1 := by
    ext z : 1
    exact star_star z
  obtain ⟨hs, hn, _, _, heq⟩ := (adjointChart F c).2 a (n+1)
  obtain ⟨_, x, b, d, q₀, hx, _, hnil, hnz, hb, hd, hq, hβ, hbr, hqq, hsk, hpol, hker, hzero⟩ :=
    unitaryProjection F a n c
  let q : Y →L[F] Y := LinearMap.toContinuousLinearMap q₀
  let ψ' := ψ.scale (c / Units.mk0 (2 : F) two_ne_zero)
  let V := upperUnipotent (n+1) E
  let Q := (lowerTriangularSubgroup (n+1) E).subgroupOf G
  obtain ⟨hV, hP, hχ, _, _, A, hA, hwt, hnear⟩ := signedDirections σ hσ n ψ'
  let α : Fˣ →* G := A.codRestrict G (fun t => (mem_groupOf_iff_fixed σ hσ _).mpr (hA t))
  have hU : IsClosed (U : Set G) := hV.preimage continuous_subtype_val
  have hQ : IsClosed (Q : Set G) := hP.preimage continuous_subtype_val
  have hc : IsLocallyConstant χ := by
    have h : Continuous (G.subtype.subgroupComap V) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact hχ.comp_continuous h
  refine ⟨hU,hc,?_⟩
  have hup (y : Y) : (∀ j k, k ≤ j → y.val j k = 0) ↔ q y = y := by
    rw [(triangular (F := F) y.val).1, Subtype.ext_iff, ← hq]
    rfl
  have hlo (y : Y) : (∀ j k, j < k → y.val j k = 0) ↔ q y = 0 := by
    rw [(triangular (F := F) y.val).2, Subtype.ext_iff, ← hq]
    rfl
  have hdir : ∀ᶠ y in 𝓝 (0 : Y), ∀ t : Fˣ,
      let g := α t * e y * (α t)⁻¹
      (g ∈ U ↔ q y = y) ∧ (g ∈ Q ↔ q y = 0) ∧
      ∀ u : U, g = u.val → (χ u)⁻¹ = inversePhase ψ β x t y := by
    have hsrc : ∀ᶠ y in 𝓝 (0 : Y), y ∈ e.source := e.open_source.mem_nhds he
    have ht : Tendsto (fun y : Y => y.val) (𝓝 0) (𝓝 0) := continuous_subtype_val.tendsto _
    filter_upwards [hsrc, ht.eventually hnear] with y hy hy'
    intro t
    obtain ⟨hu, hl, hval⟩ := hy' (e y).val (hexp y hy) t
    refine ⟨hu.trans (hup y), hl.trans (hlo y), ?_⟩
    intro u hu'
    exact (congrArg Inv.inv (hval (G.subtype.subgroupComap V u) (congrArg Subtype.val hu'))).trans
      (phase ψ β x y c t _ (hβ y))
  obtain ⟨hcon, D, C, hC, hD, hbds⟩ := signedContraction (n+1) (ContinuousLinearEquiv.refl F N) A hwt
  obtain ⟨_, _, _, hact, hcomm, _⟩ := unitaryAction F a (n+1)
  let D' (t : Fˣ) : Y →L[F] Y :=
    { toFun := fun y => α t • y
      map_add' := fun y z => smul_add (α t) y z
      map_smul' := fun r y => smul_comm (α t) r y
      cont := continuous_const_smul (α t) }
  have hnorm (t : Fˣ) (ht : ‖(t : F)‖ ≤ 1) (y : Y) :
      (q y = y → ‖D' t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖)) ∧
      (q y = 0 → ‖D' t y‖ ≤ C * ‖y‖) := by
    have he' (u : Fˣ) : ‖D' u y‖ = ‖D u y.val‖ :=
      congrArg (norm : N → ℝ) (hD u y.val).symm
    rw [he', he']
    exact ⟨fun h => (hbds t ht y.val).1 ((hup y).mpr h),
      fun h => (hbds t ht y.val).2 ((hlo y).mpr h)⟩
  have hlim (s : Fˣ) (hs : ‖(s : F)‖ < 1) (u : U) :
      Tendsto (fun k : ℕ => (α (s ^ k))⁻¹ * u.val * α (s ^ k)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    exact hcon s hs (G.subtype.subgroupComap V u)
  let ρ : G →* N := (Units.coeHom N).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  obtain ⟨L, s, ho, hlc, _, ht, hm, htests⟩ := @ordinaryFiltration F _ _ _ _ _ _ Y _ _ _ hmt
    G _ _ _ _ N _ _ _ _ Y.subtypeL ρ e ψ β hs hn x b d q
    U Q χ α D' C Topology.IsEmbedding.subtypeVal hρ he h₁ hexp hb hbr hqq hsk hpol hker hzero
      hU hQ hc hC (fun t => heq e hexp (α t)) hdir hnorm hlim
  refine ⟨x,d,L,s,hs,hn,hx,hnil,hnz,hd,ho,hlc,hm,ht,?_⟩
  intro _ _ _ _ μ _ _ dY R m
  exact htests μ dY R m

end Langlands.Endoscopy.Generic
