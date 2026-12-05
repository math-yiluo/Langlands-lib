import Langlands.Representation.NormalizedIntertwining.CocycleWeyl
import Langlands.Group.GL.InversionUnipotentHaar

/-! # Product measure for signed inversion coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
variable {N : ℕ} (B : BlockShape N)
variable (σ : Equiv.Perm (Fin B.length))

private def rootOfBlockCoordinate (d : InversionCoordinates B σ) :
    InversionRoot (coordinatePerm B σ) :=
  let C := permutedShape B σ
  ⟨(C.index d.1.1.1.1 d.2.1, C.index d.1.1.1.2 d.2.2), by
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    exact ⟨d.1.1.2, d.1.2⟩⟩

/-- Every ambient inversion root is an entry of a unique inverted block. -/
private def blockCoordinateEquiv : InversionCoordinates B σ ≃ InversionRoot (coordinatePerm B σ) :=
  Equiv.ofBijective (rootOfBlockCoordinate B σ) (by
    let C := permutedShape B σ
    constructor
    · rintro ⟨⟨⟨⟨i, j⟩, hij⟩, h⟩, ⟨a, b⟩⟩ ⟨⟨⟨⟨k, l⟩, hkl⟩, h'⟩, ⟨c, d⟩⟩ he
      have ha : (⟨i, a⟩ : C.Index) = ⟨k, c⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.1) he)
      have hb : (⟨j, b⟩ : C.Index) = ⟨l, d⟩ :=
        C.indexEquiv.injective (congrArg (fun r => r.val.2) he)
      obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp ha
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.mp hb
      cases eq_of_heq ha
      cases eq_of_heq hb
      rfl
    · rintro ⟨⟨i, j⟩, h⟩
      obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
      obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
      rw [isInversionRoot_coordinatePerm_iff,
        show C.indexEquiv ⟨k, a⟩ = C.index k a from rfl,
        show C.indexEquiv ⟨l, b⟩ = C.index l b from rfl,
        blockIndex_index, blockIndex_index] at h
      exact ⟨⟨⟨⟨(k, l), h.1⟩, h.2⟩, (a, b)⟩, rfl⟩)

private def rootEquiv {w : Equiv.Perm (Fin N)} (h : coordinatePerm B σ = w) :
    InversionCoordinates B σ ≃ InversionRoot w :=
  (blockCoordinateEquiv B σ).trans (Equiv.cast (congrArg InversionRoot h))

section Topology

variable [TopologicalSpace F.Carrier] [IsTopologicalRing F.Carrier]

private theorem inversionRadical_rootEquiv {w : Equiv.Perm (Fin N)}
    (h : coordinatePerm B σ = w) (X : InversionRoot w → F.Carrier) :
    inversionRadical B σ (X ∘ rootEquiv B σ h) = ((inversionCoordinates w).symm X).val := by
  subst w
  let C := permutedShape B σ
  apply Units.ext
  ext i j
  obtain ⟨⟨k, a⟩, rfl⟩ := C.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := C.indexEquiv.surjective j
  change inversionRadical B σ (X ∘ rootEquiv B σ rfl) (C.index k a) (C.index l b) =
    ((inversionCoordinates (coordinatePerm B σ)).symm X).val (C.index k a) (C.index l b)
  rw [inversionCoordinates_symm_entry]
  have hr : IsInversionRoot (coordinatePerm B σ) (C.index k a, C.index l b) ↔
      k < l ∧ σ⁻¹ l < σ⁻¹ k := by
    rw [isInversionRoot_coordinatePerm_iff, blockIndex_index, blockIndex_index]
    exact Iff.rfl
  let Y : C.RadicalCoordinates F.Carrier := fun ij d e =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then (X ∘ rootEquiv B σ rfl) ⟨⟨ij, h⟩, (d, e)⟩ else 0
  change C.radicalMatrix F.Carrier Y (C.index k a) (C.index l b) = _
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [C.radicalMatrix_apply_upper _ Y hkl]
    dsimp only [Y]
    by_cases hσ : σ⁻¹ l < σ⁻¹ k
    · rw [dite_eq_left hσ, dite_eq_left (hr.mpr ⟨hkl, hσ⟩)]
      rfl
    · rw [dite_eq_right hσ, dite_eq_right (fun h => hσ (hr.mp h).2),
        ite_eq_right (C.index_lt_index_of_block_lt hkl a b).ne]
  · rw [BlockShape.radicalMatrix_apply_same,
      dite_eq_right (fun h => (lt_irrefl k) (hr.mp h).1)]
    by_cases hab : a = b
    · subst b
      simp
    · simp only [ite_eq_right hab, ite_eq_right (fun h => hab ((C.index k).injective h))]
  · rw [BlockShape.radicalMatrix_apply_lower _ _ _ hlk,
      dite_eq_right (fun h => (not_lt_of_gt hlk) (hr.mp h).1),
      ite_eq_right (C.index_lt_index_of_block_lt hlk b a).ne']

private theorem inversionRadical_eq (X : InversionCoordinates B σ → F.Carrier) :
    inversionRadical B σ X =
      ((inversionCoordinates (coordinatePerm B σ)).symm (X ∘ (rootEquiv B σ rfl).symm)).val := by
  have he : (X ∘ (rootEquiv B σ rfl).symm) ∘ rootEquiv B σ rfl = X := by
    funext c
    exact congrArg X ((rootEquiv B σ rfl).symm_apply_apply c)
  simpa only [he] using inversionRadical_rootEquiv B σ rfl
    (X ∘ (rootEquiv B σ rfl).symm)

private theorem continuous_inversionRadical :
    Continuous (inversionRadical (F := F) B σ) := by
  rw [funext fun X => inversionRadical_eq B σ X]
  exact continuous_subtype_val.comp ((inversionCoordinates (coordinatePerm B σ)).symm.continuous.comp
    (continuous_pi fun r => continuous_apply ((rootEquiv B σ rfl).symm r)))

end Topology

theorem measurable_inversionQuotientPoint_borel (T : F.TopologicalData) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    letI : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Measurable (inversionQuotientPoint (F := F) B σ) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  let : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  apply Continuous.measurable
  unfold inversionQuotientPoint
  apply continuous_quot_mk.comp
  exact (((continuous_const.mul (continuous_inversionRadical B σ)).mul
    continuous_const).subtype_mk _)

variable [TopologicalSpace F.Carrier] [IsTopologicalRing F.Carrier]

private def signedCoordinates (w v : Equiv.Perm (Fin N)) (X : InversionRoot v → F.Carrier) :
    InversionRoot v → F.Carrier :=
  fun r => (-1 : F.Carrier) ^ (titsExponent w r.1.1 + titsExponent w r.1.2) * X r

private theorem signedCoordinates_radical (w v : Equiv.Perm (Fin N))
    (X : InversionRoot v → F.Carrier) :
    ((inversionCoordinates v).symm (signedCoordinates w v X)).val =
      titsSign F w * ((inversionCoordinates v).symm X).val * (titsSign F w)⁻¹ := by
  apply Units.ext
  ext i j
  rw [titsSign_conj_entry]
  simp only [inversionCoordinates_symm_entry]
  split_ifs with h hij
  · rfl
  · subst j
    simp [← two_mul, pow_mul]
  · simp

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]

private theorem measurePreserving_signedCoordinates (μ : Measure F.Carrier)
    [SigmaFinite μ] [μ.IsNegInvariant] (w v : Equiv.Perm (Fin N)) :
    MeasurePreserving (signedCoordinates w v)
      (Measure.pi fun _ : InversionRoot v => μ) (Measure.pi fun _ : InversionRoot v => μ) := by
  apply measurePreserving_pi
  intro r
  rcases neg_one_pow_eq_or F.Carrier (titsExponent w r.1.1 + titsExponent w r.1.2) with h | h
  · rw [h]
    have he : (HMul.hMul (1 : F.Carrier) : F.Carrier → F.Carrier) = id := funext one_mul
    exact he.symm ▸ MeasurePreserving.id μ
  · rw [h]
    have he : (HMul.hMul (-1 : F.Carrier) : F.Carrier → F.Carrier) = Neg.neg := funext neg_one_mul
    exact he.symm ▸ Measure.measurePreserving_neg μ

variable [SecondCountableTopology F.Carrier]
variable {σ} {τ : Equiv.Perm (Fin B.length)}
variable (h : permutationInversionCount B.length (τ * σ) =
  permutationInversionCount B.length τ + permutationInversionCount B.length σ)

include h in
set_option maxHeartbeats 1400000 in
/-- If the lengths add, the product `(w_τ n₁ w_τ⁻¹)n₂` is parametrized by the full inversion
coordinates, with the original product measure. -/
theorem exists_inversionProduct (μ : Measure F.Carrier) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsNegInvariant] :
    ∃ c : ((InversionCoordinates B σ → F.Carrier) ×
      (InversionCoordinates (permutedShape B σ) τ → F.Carrier)) →
        (InversionCoordinates B (τ * σ) → F.Carrier),
      MeasurePreserving c
        ((Measure.pi fun _ : InversionCoordinates B σ => μ).prod
          (Measure.pi fun _ : InversionCoordinates (permutedShape B σ) τ => μ))
        (Measure.pi fun _ : InversionCoordinates B (τ * σ) => μ) ∧
      ∀ X, inversionRadical B (τ * σ) (c X) =
        weylRepresentative (permutedShape B σ) τ * inversionRadical B σ X.1 *
          (weylRepresentative (permutedShape B σ) τ)⁻¹ *
          inversionRadical (permutedShape B σ) τ X.2 := by
  let C := permutedShape B σ
  let v := coordinatePerm B σ
  let w := coordinatePerm C τ
  let e₁ := rootEquiv B σ rfl
  let e₂ := rootEquiv C τ rfl
  let e₃ := rootEquiv B (τ * σ) (coordinatePerm_mul B σ τ)
  let m₁ := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot v => F.Carrier) e₁
  let m₂ := MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => F.Carrier) e₂
  let m₃ := MeasurableEquiv.piCongrLeft
    (fun _ : InversionCoordinates B (τ * σ) => F.Carrier) e₃.symm
  let ha : permutationInversionCount N (w * v) =
      permutationInversionCount N w + permutationInversionCount N v :=
    coordinatePerm_length_additive B h
  let m₄ (X : (InversionRoot v → F.Carrier) × (InversionRoot w → F.Carrier)) :=
    inversionCoordinates (w * v) (inversionProduct ha
      ((inversionCoordinates v).symm X.1) ((inversionCoordinates w).symm X.2))
  let c₁ := Prod.map m₁ m₂
  let c₂ := Prod.map (signedCoordinates (F := F) w v) (id : (InversionRoot w → F.Carrier) → _)
  let c := m₃ ∘ m₄ ∘ c₂ ∘ c₁
  refine ⟨c, ?_, ?_⟩
  · have hm₁ : MeasurePreserving m₁ (Measure.pi fun _ : InversionCoordinates B σ => μ)
        (Measure.pi fun _ : InversionRoot v => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionRoot v => μ) e₁
    have hm₂ : MeasurePreserving m₂ (Measure.pi fun _ : InversionCoordinates C τ => μ)
        (Measure.pi fun _ : InversionRoot w => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionRoot w => μ) e₂
    have hm₃ : MeasurePreserving m₃ (Measure.pi fun _ : InversionRoot (w * v) => μ)
        (Measure.pi fun _ : InversionCoordinates B (τ * σ) => μ) :=
      measurePreserving_piCongrLeft (fun _ : InversionCoordinates B (τ * σ) => μ) e₃.symm
    have hm₄ : MeasurePreserving m₄
        ((Measure.pi fun _ : InversionRoot v => μ).prod (Measure.pi fun _ : InversionRoot w => μ))
        (Measure.pi fun _ : InversionRoot (w * v) => μ) :=
      inversionProduct_measurePreserving ha μ
    have hsign := (measurePreserving_signedCoordinates μ w v).prod
      (MeasurePreserving.id (Measure.pi fun _ : InversionRoot w => μ))
    exact hm₃.comp (hm₄.comp (hsign.comp (hm₁.prod hm₂)))
  · intro X
    have he (Y : InversionRoot (w * v) → F.Carrier) : m₃ Y = Y ∘ e₃ := by
      funext i
      obtain ⟨j, rfl⟩ := e₃.symm.surjective i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₃.symm (β := fun _ => F.Carrier) Y j
    have hm₁ : m₁ X.1 = X.1 ∘ e₁.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e₁.surjective i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₁ (β := fun _ => F.Carrier) X.1 j
    have hm₂ : m₂ X.2 = X.2 ∘ e₂.symm := by
      funext i
      obtain ⟨j, rfl⟩ := e₂.surjective i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply e₂ (β := fun _ => F.Carrier) X.2 j
    have hr₂ : ((inversionCoordinates w).symm (X.2 ∘ e₂.symm)).val =
        inversionRadical C τ X.2 :=
      (inversionRadical_eq C τ X.2).symm
    change inversionRadical B (τ * σ) (m₃ (inversionCoordinates (w * v) (inversionProduct ha
      ((inversionCoordinates v).symm (signedCoordinates w v (m₁ X.1)))
      ((inversionCoordinates w).symm (m₂ X.2))))) = _
    rw [he, inversionRadical_rootEquiv, Homeomorph.symm_apply_apply, inversionProduct_val,
      signedCoordinates_radical, hm₁, hm₂, ← inversionRadical_eq B σ X.1, hr₂]
    change _ = titsLift F w * inversionRadical B σ X.1 * (titsLift F w)⁻¹ *
      inversionRadical C τ X.2
    unfold titsLift
    group

end Langlands.NormalizedIntertwining
