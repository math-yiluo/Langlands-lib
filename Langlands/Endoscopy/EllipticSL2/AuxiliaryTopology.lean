import Langlands.Endoscopy.EllipticSL2.CoverTopology
import Langlands.Endoscopy.EllipticSL2.Auxiliary
import Langlands.Topology.LocallyProfiniteProof
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Descent of regularity for the auxiliary torus -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {d : F}
  {ρ : (Extension d)ˣ →* ℂˣ}

/-- In the totally disconnected case it suffices to require continuity of the character. -/
theorem auxiliaryCharacter_isLocallyConstant [TotallyDisconnectedSpace F] (hρ : Continuous ρ) :
    IsLocallyConstant ρ := by
  have : LocallyCompactSpace (Extension d) :=
    (extensionCoordinates d).isClosedEmbedding.locallyCompactSpace
  have hd : TotallyDisconnectedSpace (Extension d)ˣ := by
    refine ⟨fun S _ hS x hx y hy => ?_⟩
    have h := hS.image _ ((extensionCoordinates d).continuous.comp Units.continuous_val).continuousOn
    exact Units.ext ((extensionCoordinates d).injective
      (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)))
  have h : Langlands.Topology.IsLocallyProfinite (Extension d)ˣ :=
    Langlands.Topology.isLocallyProfinite_iff_mathlib.mpr ⟨inferInstance, inferInstance, hd⟩
  have : NonarchimedeanGroup (Extension d)ˣ := by
    refine { is_nonarchimedean := fun U hU => ?_ }
    obtain ⟨V, _, hV⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp h |>.2 U hU
    exact ⟨V, hV⟩
  have hc := Langlands.RankinSelberg.isLocallyConstant_of_continuous_complex_character ρ hρ
  refine (IsLocallyConstant.iff_exists_open _).mpr (fun y => ?_)
  obtain ⟨U, ho, hy, he⟩ := (IsLocallyConstant.iff_exists_open _).mp hc y
  exact ⟨U, ho, hy, fun x hx => Units.ext (he x hx)⟩

variable [CharZero F] [Fact (¬ IsSquare d)]

/-- One compact set works for the support modulo scalar units of every function. -/
theorem exists_compact_scalarRepresentatives (d : F) [Fact (¬ IsSquare d)] :
    ∃ C : Set (Extension d)ˣ, IsCompact C ∧ ∀ y : (Extension d)ˣ,
      ∃ x ∈ C, ∃ u : Fˣ, x * scalarUnits d u = y := by
  obtain ⟨C,hC,h⟩ := exists_compact_hilbertMap d
  refine ⟨C, hC, fun y => ?_⟩
  obtain ⟨x,hx,he⟩ : hilbertMap d y ∈ hilbertMap d '' C := h.symm ▸ Set.mem_univ _
  obtain ⟨u,hu⟩ := (hilbertMap_eq_one_iff (d := d) (y / x)).mp (by
    rw [map_div, he, div_self'])
  exact ⟨x,hx,u,by rw [hu, mul_div_cancel]⟩

omit [CharZero F] [Fact (¬ IsSquare d)] [ProperSpace F] in
theorem auxiliaryLift_untwist (f : Torus d → ℂ) :
    (fun y => (auxiliaryLift ρ f).val y / (ρ y : ℂ)) = f ∘ hilbertMap d := by
  funext y
  exact mul_div_cancel_right₀ _ (ρ y).ne_zero

theorem auxiliaryLift_continuous_iff (hρ : Continuous ρ) (f : Torus d → ℂ) :
    Continuous (auxiliaryLift ρ f).val ↔ Continuous f := by
  rw [(hilbertMap_isQuotientMap d).continuous_iff (g := f)]
  constructor
  · intro h
    rw [← auxiliaryLift_untwist (ρ := ρ)]
    exact h.div (Units.continuous_val.comp hρ) (fun y => (ρ y).ne_zero)
  · intro h
    exact h.mul (Units.continuous_val.comp hρ)

theorem auxiliaryLift_isLocallyConstant_iff (hρ : IsLocallyConstant ρ) (f : Torus d → ℂ) :
    IsLocallyConstant (auxiliaryLift ρ f).val ↔ IsLocallyConstant f := by
  constructor
  · intro h
    have hc : IsLocallyConstant (f ∘ hilbertMap d) := by
      rw [← auxiliaryLift_untwist (ρ := ρ)]
      exact h.comp₂ hρ (fun x y => x / (y : ℂ))
    exact fun S => (hilbertMap_isQuotientMap d).isCoinducing.isOpen_preimage.mp (hc S)
  · intro h
    exact (h.comp_continuous (hilbertMap_continuous d)).comp₂ hρ (fun x y => x * (y : ℂ))

variable (hl : LocalClasses d)

omit [CharZero F] in
theorem auxiliarySection_continuous (d : F) [Fact (¬ IsSquare d)] :
    Continuous (auxiliarySection d) := by
  exact (continuous_id.prodMk ((rootSection_continuous d).comp
    (hilbertMap_continuous d))).subtype_mk (fun _ => rfl)

theorem auxiliaryMu_continuous_iff : Continuous (auxiliaryMu ρ hl) ↔ Continuous ρ := by
  constructor
  · intro h
    exact (h.comp (auxiliarySection_continuous d)).congr (auxiliaryMu_section ρ hl)
  · intro h
    exact ((liftSign_continuous hl).comp continuous_subtype_val.snd).mul
      (h.comp continuous_subtype_val.fst)

/-- The comparison character for the subspace topology on the fibre product. -/
def continuousAuxiliaryMu (hρ : Continuous ρ) : auxiliaryPullback d →ₜ* ℂˣ where
  toMonoidHom := auxiliaryMu ρ hl
  continuous_toFun := (auxiliaryMu_continuous_iff hl).mpr hρ

theorem auxiliaryMu_isLocallyConstant_iff :
    IsLocallyConstant (auxiliaryMu ρ hl) ↔ IsLocallyConstant ρ := by
  constructor
  · intro h
    have he : auxiliaryMu ρ hl ∘ auxiliarySection d = ρ := funext (auxiliaryMu_section ρ hl)
    rw [← he]
    exact h.comp_continuous (auxiliarySection_continuous d)
  · intro h
    exact ((liftSign_isLocallyConstant hl).comp_continuous continuous_subtype_val.snd).comp₂
      (h.comp_continuous continuous_subtype_val.fst) (· * ·)

omit [ProperSpace F] in
theorem auxiliaryComparison_lift (f : Torus d → ℂ) :
    auxiliaryComparison ρ hl (genuineEquiv hl f) = auxiliaryLift ρ f := by
  simp [auxiliaryComparison]

theorem auxiliaryComparison_continuous_iff (hρ : Continuous ρ) (f : genuineSpace d) :
    Continuous (auxiliaryComparison ρ hl f).val ↔ Continuous f.val := by
  obtain ⟨g, rfl⟩ := (genuineEquiv hl).surjective f
  rw [auxiliaryComparison_lift, auxiliaryLift_continuous_iff hρ, genuineEquiv_continuous_iff]

theorem auxiliaryComparison_isLocallyConstant_iff (hρ : IsLocallyConstant ρ)
    (f : genuineSpace d) :
    IsLocallyConstant (auxiliaryComparison ρ hl f).val ↔ IsLocallyConstant f.val := by
  obtain ⟨g, rfl⟩ := (genuineEquiv hl).surjective f
  rw [auxiliaryComparison_lift, auxiliaryLift_isLocallyConstant_iff hρ,
    genuineEquiv_isLocallyConstant_iff]

end Langlands.Endoscopy.EllipticSL2
