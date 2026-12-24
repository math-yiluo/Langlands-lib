import Langlands.Endoscopy.Cover.QuadraticWeilCochain
import Langlands.Endoscopy.TransferFactor.SL2Comparison

/-! # Realization of the elliptic SL₂ comparison on the relative Weil group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus Parameter
open scoped Classical
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)] {u : Fˣ}
local notation "W" => Relative d u
local notation "q" => fieldProjection d u
local notation "ρ" => fieldSign d
local notation "m" => relativeSection d u

omit [CharZero F] [Fact (¬ IsSquare d)] in
private theorem empty_tits {I : Type} (G : Subgroup (ComplexGL 3 × W))
    (P : RootPairing I ℤ ℤ ℤ) (b : P.Base) (x : I → Multiplicative ℂ →* ComplexGL 3) :
    IsDualTitsElement G P b SL2.j x 1 1 :=
  ⟨[], [], rfl, fun _ _ => Nat.zero_le _, .nil, rfl⟩

omit [CharZero F] [Fact (¬ IsSquare d)] in
private theorem section_tits (w : W) :
    ∃ ω, IsDualTitsElement (lgroup W).untwisted.group SL2.ambientPairing SL2.ambientBase
      SL2.j SL2.pinnedRoots ω (m w) := by
  rw [relativeSection, weylHom_apply]
  split
  · exact ⟨1, empty_tits _ _ _ _⟩
  · exact ⟨_, SL2.pinnedTits W⟩

/-- In the ambient group the χ-embedding is the normalized matrix homomorphism. -/
theorem fieldProjection_ambient {χ : (Extension d)ˣ →* ℂˣ}
    (hu : u ∉ normSubgroup d) (hχ : IsChi d χ) :
    IsChiEmbedding (lgroup W).untwisted.group SL2.ambientPairing SL2.ambientBase ρ ρ q
      (weilChi d u χ) SL2.j SL2.pinnedRoots 1 (relativeChiMatrix u χ) := by
  rw [IsChiEmbedding, SL2.ambientPairing_roots]
  refine ⟨fieldWeil_data hu hχ, _, _, _, _, fieldWeil_choices hu hχ, ?_⟩
  intro w
  obtain ⟨ω, hω⟩ := section_tits w
  refine ⟨ω, m w, ⟨hω, ?_⟩, ?_⟩
  · intro t
    simp only [Pi.one_apply, inv_one, one_mul, mul_one]
    exact (relativeSection_act d u w t).trans (congrArg SL2.j (fieldProjection_dual d u w t).symm)
  · change (SL2.j (relativeParameter d u (inverseRestriction χ) w))⁻¹ * m w =
      SL2.j (fieldCochain d u χ w) * m w * 1
    erw [← fieldCochain_inv u hχ, map_inv SL2.j, inv_inv, mul_one]

private theorem fieldProjection_toral (χ : (Extension d)ˣ →* ℂˣ) :
    IsChiEmbedding (endoscopicGroup (q).ker (fieldProjection_index d u))
      SL2.toralPairing SL2.toralBase ρ ρ q (weilChi d u χ) SL2.j SL2.xH m m := by
  rw [IsChiEmbedding, SL2.toralPairing_roots]
  refine ⟨?_, ∅, fun _ => ∅, fun _ => 1, fun _ => 1, ?_, ?_⟩
  · constructor <;> simp
  · constructor <;> simp
  · intro w
    refine ⟨1, 1, ⟨empty_tits _ _ _ _, ?_⟩, ?_⟩
    · intro t
      rw [one_mul, inv_one, mul_one]
      exact (relativeSection_act d u w t).trans (congrArg SL2.j (fieldProjection_dual d u w t).symm)
    · simp [chiCochain, gaugeSign]

theorem weilChoice_pairing (hl : LocalClasses d) (hu : u ∉ normSubgroup d) :
    IsTorusPairing q ρ (relativePair d u) := by
  have hp := relativePair_isTorusPairing hl hu
  constructor
  · intro c c' hc hc'
    simp only [IsDualCocycle, fieldProjection_dual] at hc hc'
    exact hp.map_mul c c' hc hc'
  · intro t
    simp only [fieldProjection_dual]
    exact hp.coboundary t

variable [TopologicalSpace (Relative d u)] (ho : IsOpen ((parity d u).ker : Set (Relative d u)))
  (χ : (Extension d)ˣ →* ℂˣ) (s : Fˣ)

/-- The eigenvalue choice using the quadratic crossed product, its Hilbert pairing,
and the pinning with simple representative `weyl`. -/
def weilChoice : SL2.Choice d W where
  «q» := fieldProjection d u
  index := fieldProjection_index d u
  isOpen := by rw [fieldProjection_ker]; exact ho
  lift := unitLift d u
  «ρ» := fieldSign d
  P := SL2.ambientPairing
  b := SL2.ambientBase
  PH := SL2.toralPairing
  bH := SL2.toralBase
  x := SL2.pinnedRoots
  a := fieldA d s
  chi := fieldChi d χ
  weilChi := weilChi d u χ
  pair := relativePair d u

theorem weilChoice_section : SL2.sectionH (weilChoice ho χ s) = ⇑(relativeSection d u) := by
  funext w
  change weylHom (q).ker (fieldProjection_index d u) w = relativeSection d u w
  rw [relativeSection, weylHom_apply, weylHom_apply, fieldProjection_ker]

variable [IsTopologicalGroup (Relative d u)] {χ}

theorem weilChoice_comparison (hu : u ∉ normSubgroup d) (hχ : IsChi d χ) :
    SL2.IsComparison (weilChoice ho χ s) (relativeParameter d u (inverseRestriction χ)) := by
  refine ⟨SL2.ambientSplitting W, SL2.toralSplitting _ _, relativeChiMatrix u χ,
    relativeSection d u, fieldProjection_ambient hu hχ, ?_, ?_⟩
  · rw [weilChoice_section]
    exact fieldProjection_toral χ
  · intro w
    change m w = SL2.j _ * ((SL2.j _)⁻¹ * m w)
    rw [mul_inv_cancel_left]

theorem weilChoice_isChoice (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hχ : IsChi d χ) :
    SL2.IsChoice (weilChoice ho χ s) χ s := by
  refine ⟨SL2.ambientPairing_roots, SL2.ambientBase_subsingleton, rfl,
    ⟨conjugation d, fieldSign_conjugation d 2⟩, ?_, fieldSign_rational d,
    fieldA_data d s, fieldA_two d s, fieldChi_data hχ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rcases aut_cases d σ with rfl | rfl
    · left
      exact DFunLike.congr_fun (map_one (fieldSign d)) 2
    · exact Or.inr (fieldSign_conjugation d 2)
  · intro y
    simp [weilChoice, fieldChi]
  · intro y
    change unitLift d u y ∈ (q).ker
    rw [fieldProjection_ker]
    rfl
  · intro y
    change weilChi d u χ 2 (unitLift d u y) = χ y
    rfl
  · exact ⟨_, SL2.rankOne_galois _ _, SL2.rankOne_galois _ _, SL2.toralSubpairing,
      weilChoice_pairing hl hu, _, weilChoice_comparison ho s hu hχ, rfl⟩

theorem weilChoice_torusTerm (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hχ : IsChi d χ)
    (z : Torus d) :
    SL2.HasValue (weilChoice ho χ s) z (inverseRestriction χ z) ∧
      SL2.torusTerm (weilChoice ho χ s) z = inverseRestriction χ z :=
  relativeChoice_torusTerm (weilChoice ho χ s) (weilChoice_isChoice ho s hl hu hχ)
    rfl hl hu hχ z

end Langlands.Endoscopy.Cover.EndoscopicSL2
