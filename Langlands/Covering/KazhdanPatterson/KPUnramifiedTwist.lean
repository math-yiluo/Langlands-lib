import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Representation.Conductor.UnramifiedPrincipalSeries
import Langlands.GroupTheory.ProPCharacters

/-! # Unramified twists of genuine principal-series inducing data -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape upperUnipotent)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (projection projection_inl)
open Conductor.UnramifiedPrincipalSeries (character ord valuation_eq_pow_ord)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The diagonal unramified character with uniformizer values `z i` in the individual
    diagonal positions. -/
def kpUnramifiedDiagonalCharacter (z : Fin r → ℂˣ) : (Fin r → Fˣ) →* ℂˣ :=
  ∏ i : Fin r, (character hϖ (z i)).comp (Pi.evalMonoidHom (fun _ : Fin r => Fˣ) i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kpUnramifiedDiagonalCharacter_apply (z : Fin r → ℂˣ) (t : Fin r → Fˣ) :
    kpUnramifiedDiagonalCharacter hϖ z t = ∏ i, z i ^ ord hϖ (t i) := by
  simp [kpUnramifiedDiagonalCharacter]

/-- The restriction to the covered torus is pulled back from its diagonal projection. -/
def kpUnramifiedTorusCharacter (z : Fin r → ℂˣ) : leviPreimage (BlockShape.singletons r) σ →* ℂˣ :=
  (kpUnramifiedDiagonalCharacter hϖ z).comp (kpTorusCoordinates σ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coe_kpTorusCoordinates (x : leviPreimage (BlockShape.singletons r) σ) (i : Fin r) :
    (kpTorusCoordinates σ x i : F) = projection σ x.val i i := by
  have h := congrArg (fun g : GeneralLinear r F => g i i) (diagonalUnits_kpTorusCoordinates σ x)
  simpa [GeneralLinear.Iwasawa.diagonalUnits_val] using h

/-- The torus coordinates are continuous for the supplied cover topology. -/
theorem continuous_kpTorusCoordinates :
    letI := D.topology
    Continuous (kpTorusCoordinates σ) := by
  let : TopologicalSpace σ.Extension := D.topology
  apply continuous_pi
  intro i
  apply Units.continuous_iff.mpr
  have hc : Continuous (fun x : leviPreimage (BlockShape.singletons r) σ =>
      (kpTorusCoordinates σ x i : F)) := by
    simp only [coe_kpTorusCoordinates]
    exact (GeneralLinear.entry i i).continuous.comp
      (D.continuous_projection.comp continuous_subtype_val)
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine ⟨hc, ?_⟩
  convert hc.comp (continuous_inv (G := leviPreimage (BlockShape.singletons r) σ)) using 1
  ext x
  simp only [Function.comp_apply, map_inv, Pi.inv_apply]

/-- The unramified torus character is locally constant in the cover topology. -/
theorem isLocallyConstant_kpUnramifiedTorusCharacter (z : Fin r → ℂˣ) :
    letI := D.topology
    IsLocallyConstant (kpUnramifiedTorusCharacter hϖ σ z) := by
  let : TopologicalSpace σ.Extension := D.topology
  let f (i : Fin r) (x : leviPreimage (BlockShape.singletons r) σ) :=
    character hϖ (z i) (kpTorusCoordinates σ x i)
  have hf (i : Fin r) : IsLocallyConstant (f i) :=
    (Langlands.ProP.isLocallyConstant_of_isOpen_ker _
      (Conductor.UnramifiedPrincipalSeries.isOpen_ker_character hϖ (z i))).comp_continuous
      ((continuous_apply i).comp (continuous_kpTorusCoordinates σ D))
  have hp (S : Finset (Fin r)) : IsLocallyConstant (fun x => ∏ i ∈ S, f i x) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Function.const_def] using (IsLocallyConstant.const (1 : ℂˣ))
    | insert i S hi ih => simpa only [Finset.prod_insert hi] using (hf i).comp₂ ih (· * ·)
  have he : (kpUnramifiedTorusCharacter hϖ σ z : _ → ℂˣ) = fun x => ∏ i, f i x := by
    funext x
    simp [kpUnramifiedTorusCharacter, f]
  rw [he]
  exact hp Finset.univ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpUnramifiedTorusCharacter_coefficient (z : Fin r → ℂˣ) (a : rootsOfUnity n F) :
    kpUnramifiedTorusCharacter hϖ σ z (leviCoefficientInclusion σ (BlockShape.singletons r) a) = 1 := by
  have h : kpTorusCoordinates σ (leviCoefficientInclusion σ (BlockShape.singletons r) a) = 1 := by
    funext i
    apply Units.ext
    rw [coe_kpTorusCoordinates]
    change projection σ (NormalizedTwoCocycle.Extension.inl σ a) i i = (1 : F)
    rw [projection_inl]
    exact Matrix.one_apply_eq i
  change kpUnramifiedDiagonalCharacter hϖ z
    (kpTorusCoordinates σ (leviCoefficientInclusion σ (BlockShape.singletons r) a)) = 1
  rw [h, map_one]

namespace KPPrincipalSeriesCharacter

/-- Unramified twist of the genuine inducing datum on its original maximal
    commutative subgroup. The coefficient character is unchanged. -/
def unramifiedTwist {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (P : KPPrincipalSeriesCharacter σ D ε) (z : Fin r → ℂˣ) : KPPrincipalSeriesCharacter σ D ε := by
  letI := D.topology
  refine { P with
    character := P.character * (kpUnramifiedTorusCharacter hϖ σ z).comp P.subgroup.subtype
    continuous_character := P.continuous_character.mul
      ((isLocallyConstant_kpUnramifiedTorusCharacter hϖ σ D z).continuous.comp continuous_subtype_val)
    coefficient := ?_ }
  intro a
  change P.character ⟨_, P.maximal.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)⟩ *
    kpUnramifiedTorusCharacter hϖ σ z (leviCoefficientInclusion σ (BlockShape.singletons r) a) = ε.val a
  rw [P.coefficient, kpUnramifiedTorusCharacter_coefficient, mul_one]

end KPPrincipalSeriesCharacter

/-- The Iwasawa multiplier for the unramified twist, evaluated after projection to the
    linear group. Its exponents are intrinsic to the matrix's right integral coset. -/
def kpUnramifiedIwasawaMultiplier {s : ℕ}
    (z : Fin (s + 1) → ℂˣ) (x : GeneralLinear (s + 1) F) : ℂˣ :=
  ∏ i, z i ^ exponent hϖ x i

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kpUnramifiedIwasawaMultiplier_mul_integral {s : ℕ} (z : Fin (s + 1) → ℂˣ)
    (x : GeneralLinear (s + 1) F) {k : GeneralLinear (s + 1) F}
    (hk : k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F).integer s) :
    kpUnramifiedIwasawaMultiplier hϖ z (x * k) = kpUnramifiedIwasawaMultiplier hϖ z x := by
  simp only [kpUnramifiedIwasawaMultiplier, GeneralLinear.Iwasawa.exponent_mul_integral hϖ x hk]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpUnramifiedIwasawaMultiplier_unipotent_mul {s : ℕ} (z : Fin (s + 1) → ℂˣ)
    (x : GeneralLinear (s + 1) F) {u : GeneralLinear (s + 1) F} (hu : u ∈ upperUnipotent (s + 1) F) :
    kpUnramifiedIwasawaMultiplier hϖ z (u * x) = kpUnramifiedIwasawaMultiplier hϖ z x := by
  simp only [kpUnramifiedIwasawaMultiplier, GeneralLinear.Iwasawa.exponent_unipotent_mul hϖ x hu]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonal_conjugates_upperUnipotent {s : ℕ} (t : Fin s → Fˣ)
    {u : GeneralLinear s F} (hu : u ∈ upperUnipotent s F) :
    diagonalUnits t * u * (diagonalUnits t)⁻¹ ∈ upperUnipotent s F := by
  rw [← map_inv]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change (diagonalUnits t * u * diagonalUnits t⁻¹) i j = 0
    rw [GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply, hu.1 hij, mul_zero, zero_mul]
  · change (diagonalUnits t * u * diagonalUnits t⁻¹) i i = 1
    rw [GeneralLinear.Iwasawa.diagonalUnits_mul_mul_apply, hu.2 i, mul_one]
    simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exponent_diagonalUnits_mul {s : ℕ} (t : Fin (s + 1) → Fˣ) (x : GeneralLinear (s + 1) F) :
    exponent hϖ (diagonalUnits t * x) = fun i => ord hϖ (t i) + exponent hϖ x i := by
  let lam : Fin (s + 1) → ℤ := fun i => ord hϖ (t i)
  set e : Fin (s + 1) → Fˣ := fun i => (ϖ ^ lam i)⁻¹ * t i
  have he (i : Fin (s + 1)) : (ValuativeRel.valuation F) (e i : F) = 1 := by
    simp only [e, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      Units.val_zpow_eq_zpow_val, map_zpow₀, valuation_eq_pow_ord hϖ (t i)]
    exact inv_mul_cancel₀ (zpow_ne_zero _ (GeneralLinear.Iwasawa.valuation_pos _ ϖ).ne')
  obtain ⟨u, hu, k, hk, hx⟩ := GeneralLinear.Iwasawa.exists_eq_exponent hϖ x
  have ht : diagonalUnits t * torus ϖ (exponent hϖ x) =
      torus ϖ (lam + exponent hϖ x) * diagonalUnits e := by
    rw [torus, torus, ← map_mul, ← map_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, Pi.add_apply, e, zpow_add]
    group
    exact mul_comm _ _
  refine GeneralLinear.Iwasawa.exponent_eq hϖ (diagonal_conjugates_upperUnipotent t hu)
    (mul_mem (GeneralLinear.Iwasawa.diagonalUnits_mem _ e he) hk) ?_
  calc
    diagonalUnits t * x = (diagonalUnits t * u * (diagonalUnits t)⁻¹) *
        ((diagonalUnits t * torus ϖ (exponent hϖ x)) * k) := by nth_rw 1 [hx]; group
    _ = _ := by
      simp only [ht, mul_assoc]
      rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Iwasawa multiplier has left diagonal covariance by the unramified character. -/
theorem kpUnramifiedIwasawaMultiplier_diagonalUnits_mul {s : ℕ} (z : Fin (s + 1) → ℂˣ)
    (t : Fin (s + 1) → Fˣ) (x : GeneralLinear (s + 1) F) :
    kpUnramifiedIwasawaMultiplier hϖ z (diagonalUnits t * x) =
      kpUnramifiedDiagonalCharacter hϖ z t * kpUnramifiedIwasawaMultiplier hϖ z x := by
  simp only [kpUnramifiedIwasawaMultiplier, exponent_diagonalUnits_mul, kpUnramifiedDiagonalCharacter_apply,
    zpow_add, Finset.prod_mul_distrib]

end Langlands.KazhdanPatterson
