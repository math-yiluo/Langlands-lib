import Langlands.Endoscopy.EllipticSL2.CharacterCoefficients
import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Global.RankinSelberg.EqualAnalyticFourierSeries
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Recovering functions on elliptic tori from character integrals -/

noncomputable section

open MeasureTheory Langlands.Global.RankinSelbergGlobal.EqualAnalytic
open scoped Topology

namespace Langlands.Endoscopy.EllipticSL2

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

/-- The point separation property needed for Fourier uniqueness on the torus. -/
def CharactersSeparate (G : Type) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ x y : G, x ≠ y → ∃ θ : G →ₜ* ℂˣ, θ x ≠ θ y

omit [IsTopologicalGroup G] [T2Space G] in
theorem norm_compactCharacter (θ : G →ₜ* ℂˣ) (x : G) : ‖(θ x : ℂ)‖ = 1 := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (Units.continuous_val.comp θ.continuous).norm.continuousOn
  have hp : 0 < ‖(θ a : ℂ)‖ := norm_pos_iff.mpr (θ a).ne_zero
  have h (b : G) : ‖(θ b : ℂ)‖ ≤ 1 := by
    have h' : ‖(θ (b * a) : ℂ)‖ ≤ ‖(θ a : ℂ)‖ := ha (Set.mem_univ _)
    rw [map_mul, Units.val_mul, norm_mul] at h'
    exact (mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul])
  refine le_antisymm (h x) ?_
  have hi := h x⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
  exact (inv_le_one₀ (norm_pos_iff.mpr (θ x).ne_zero)).mp hi

private def charMap (i : Additive (G →ₜ* ℂˣ)) : C(G, ℂ) :=
  ⟨fun x => (i.toMul x : ℂ), Units.continuous_val.comp i.toMul.continuous⟩

omit [IsTopologicalGroup G] [T2Space G] in
private theorem isCharacterFamily_charMap : IsCharacterFamily (charMap (G := G)) where
  zero := by ext; rfl
  add _ _ := by ext; rfl
  neg i := by
    ext x
    change (↑(i.toMul x)⁻¹ : ℂ) = star (i.toMul x : ℂ)
    rw [Units.val_inv_eq_inv_val]
    exact Complex.inv_eq_conj (norm_compactCharacter i.toMul x)
  norm_apply i x := norm_compactCharacter i.toMul x

section Integrals

variable [MeasurableSpace G] [BorelSpace G] (dt : Measure G) [dt.IsHaarMeasure]

omit [IsTopologicalGroup G] in
theorem eq_of_characterIntegral_eq (hs : CharactersSeparate G) {g h : G → ℂ}
    (hg : Continuous g) (hh : Continuous h) (he : characterIntegral dt g = characterIntegral dt h) :
    g = h := by
  let ν := (dt Set.univ)⁻¹ • dt
  have : ν.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul dt (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have sep : ∀ x y : G, x ≠ y → ∃ i, charMap i x ≠ charMap i y := by
    intro x y hxy
    obtain ⟨θ,hθ⟩ := hs x y hxy
    exact ⟨Additive.ofMul θ, fun heq => hθ (Units.ext heq)⟩
  let f : C(G, ℂ) := ⟨fun x => g x - h x, hg.sub hh⟩
  have hz : f = 0 := by
    apply eq_zero_of_fourierCoeff_eq_zero ν isCharacterFamily_charMap sep
    intro i
    let θ := (-i).toMul
    have hc : (fun x => star (charMap i x)) = fun x => (θ x : ℂ) := by
      funext x
      exact congrArg (fun p : C(G, ℂ) => p x) (isCharacterFamily_charMap.neg i).symm
    unfold Global.RankinSelbergGlobal.EqualAnalytic.fourierCoeff ν
    simp_rw [congrFun hc]
    rw [integral_smul_measure]
    have hi {u : G → ℂ} (hu : Continuous u) : Integrable (fun x => u x * (θ x : ℂ)) dt :=
      (hu.mul (Units.continuous_val.comp θ.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change _ • (∫ x, (g x - h x) * (θ x : ℂ) ∂dt) = 0
    simp_rw [sub_mul]
    rw [integral_sub (hi hg) (hi hh)]
    change _ • (characterIntegral dt g θ - characterIntegral dt h θ) = 0
    rw [he, sub_self, smul_zero]
  funext x
  exact sub_eq_zero.mp (congrArg (fun p : C(G, ℂ) => p x) hz)

theorem characterPolynomial_eq (hs : CharactersSeparate G) {g : G → ℂ} (hg : Continuous g)
    (hc : (Function.support (characterIntegral dt g)).Finite) :
    characterPolynomial dt (characterIntegral dt g) hc = g := by
  apply eq_of_characterIntegral_eq dt hs _ hg
  · exact funext (characterIntegral_polynomial dt _ hc)
  · unfold characterPolynomial
    exact continuous_finsetSum _ fun θ _ =>
      continuous_const.mul (Units.continuous_val.comp θ⁻¹.continuous)

end Integrals

theorem charactersSeparate_of_totallyDisconnected [TotallyDisconnectedSpace G] :
    CharactersSeparate G := by
  intro x y hxy
  have hnhds : ({x / y}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using (div_ne_one.mpr hxy).symm)
  obtain ⟨H, _, hH⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ hnhds
  let Q := G ⧸ H.toSubgroup
  let : Finite Q := Subgroup.quotient_finite_of_isOpen H.toSubgroup H.isOpen
  let : DiscreteTopology Q := QuotientGroup.discreteTopology H.isOpen
  let q : G →ₜ* Q :=
    { QuotientGroup.mk' H.toSubgroup with continuous_toFun := QuotientGroup.continuous_mk }
  have hq : q (x / y) ≠ 1 := fun he =>
    hH ((QuotientGroup.eq_one_iff _).mp he) rfl
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr
    (show Additive.ofMul (q (x / y)) ≠ (0 : Additive Q) from hq)
  let φ : Q →* ℂ :=
    { toFun := fun a => ψ (Additive.ofMul a)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun a b => ψ.map_add_eq_mul (Additive.ofMul a) (Additive.ofMul b) }
  let θ : Q →ₜ* ℂˣ := { φ.toHomUnits with continuous_toFun := continuous_of_discreteTopology }
  refine ⟨θ.comp q, fun he => hψ ?_⟩
  have h : θ.comp q (x / y) = 1 := by rw [map_div, div_eq_one.mpr he]
  exact congrArg Units.val h

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

theorem charactersSeparate_realTorus (d : ℝ) [Fact (¬ IsSquare d)] :
    CharactersSeparate (Torus d) := by
  let e := complexCoordinates d
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  let θ : Torus d →ₜ* ℂˣ :=
    { (Units.map e.toMonoidHom).comp (Torus d).subtype with
      continuous_toFun := by
        rw [Units.continuous_iff]
        exact ⟨hc.comp (Units.continuous_val.comp (torus_val_continuous d)),
          hc.comp (Units.continuous_coe_inv.comp (torus_val_continuous d))⟩ }
  intro x y hxy
  exact ⟨θ, fun he => hxy (Subtype.ext (Units.ext (e.injective (congrArg Units.val he))))⟩

end Langlands.Endoscopy.EllipticSL2
