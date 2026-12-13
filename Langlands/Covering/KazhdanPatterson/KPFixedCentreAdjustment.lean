import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarPower

/-! # Prescribing the whole central character of a local lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)
open NormalizedTwoCocycle.Extension (inl projection inl_mul_sectionMap)
open Subgroup (center)
open KTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "G" => K.pointwiseMul (determinantTwist H c)

/-- The central character and the character identity hold on the same
covered representation. -/
def IsKPCharacterLiftWithCentre (D : LocalSplitData (projection G))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (Ω : center (G).Extension →* ℂˣ)
    (ρ : Representation ℂ (G).Extension V) (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  HasScalarCharacter ρ (center (G).Extension).subtype Ω ∧ IsKPCharacterLift hn K H c D ε ρ π

omit [NeZero n] in
include hA in
/-- Change the central character by a twist preserving the character lift.
Agreement on the coefficient subgroup and the scalar powers suffices. -/
theorem IsKPCharacterLift.adjustCentre (hr : 0 < r)
    (hG : ∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hsk : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a)
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {Ω ω : center (G).Extension →* ℂˣ}
    {ρ : Representation ℂ (G).Extension V} {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π)
    (hω : HasScalarCharacter ρ (center (G).Extension).subtype ω)
    (hε : ∀ a, Ω ⟨inl G a, (G).inl_mem_center a⟩ = ε.val a)
    (hp : ∀ a, Ω ⟨_, scalarPowerLift_mem_center G n hA a⟩ =
      ω ⟨_, scalarPowerLift_mem_center G n hA a⟩) :
    ∃ χ : (G).Extension →* ℂˣ, (letI := D.topology; IsOpen (χ.ker : Set (G).Extension)) ∧
      (∀ x ∈ determinantPowerPreimage G n, χ x = 1) ∧
      IsKPCharacterLiftWithCentre hn K H c D ε Ω (twist χ ρ) π := by
  let := D.topology
  let := D.isTopologicalGroup
  have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp h.1
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G).Extension) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let B := CuspidalSupport.LeviAdmissibility.oneBlock r hr
  have hagree (z : center (G).Extension) (hz : z.val ∈ powerLeviPreimage B n G) :
      (Ω / ω) z = 1 := by
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n G H c hG hr hsk hn hA hrad
      z.property (powerLeviPreimage_le_determinantPowerPreimage B n G hz)
    let u : center (G).Extension := ⟨inl G z.val.left, (G).inl_mem_center _⟩
    let w : center (G).Extension := ⟨_, scalarPowerLift_mem_center G n hA b⟩
    have he : z = u * w := by
      apply Subtype.ext
      change z.val = inl G z.val.left * scalarPowerLift G n b
      rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
    have hu : Ω u = ω u := by
      apply Units.ext
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← hω]
      exact (congrArg (fun q : ℂˣ => (q : ℂ) • v) (hε z.val.left)).trans (h.2.1 _ v).symm
    have hw : Ω w = ω w := hp b
    rw [MonoidHom.div_apply, div_eq_one, he, map_mul, map_mul, hu, hw]
  obtain ⟨χ, hχ, hdet⟩ := exists_smoothCharacter_extend_center_of_powerLevi B n G H c hG hr
    hsk hn hA hrad D (Ω / ω) hagree
  refine ⟨χ.toMonoidHom, χ.isOpen_ker, hdet, ?_,
    h.twist_of_determinantPower hn K H c D ε χ.toMonoidHom χ.isOpen_ker hdet⟩
  intro z y
  change (χ.toMonoidHom z.val : ℂ) • ρ ((center (G).Extension).subtype z) y = (Ω z : ℂ) • y
  rw [hω, smul_smul, ← Units.val_mul, hχ, MonoidHom.div_apply, div_mul_cancel]

/-- Prescribe the covered character for an arbitrary lift of a representation
with compatible linear character, assuming the two local character inputs. -/
theorem IsKPCharacterLift.withCentre_of_support [CharZero F]
    (support : KPGoodRegularSupportStatement) (localChar : KPCharacterLocalIntegrabilityStatement)
    (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r)
    (hc : (typeASteinbergProjection r F).ker ≤ center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : center σ.Extension →* ℂˣ) (ω : Fˣ →* ℂˣ)
      (ρ : Representation ℂ σ.Extension V) (π : Representation ℂ (GeneralLinear r F) W),
      IsKPCharacterLift hn κ H c D ε ρ π → HasScalarCharacter π scalar ω →
      (∀ a, Ω ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a) →
      (∀ a, Ω ⟨_, scalarPowerLift_mem_center σ n hA a⟩ = ω a) →
      ∃ ρ' : Representation ℂ σ.Extension V, IsKPCharacterLiftWithCentre hn κ H c D ε Ω ρ' π := by
  intro κ σ D ε Ω ω ρ π hl hω hε hp
  let := D.topology
  let L : KPGenuineSmoothRep.{0, 0} σ D.topology ε :=
    ⟨SmoothRep.of ρ hl.2.2.2.choose.1, hl.2.1⟩
  obtain ⟨η, hη⟩ := exists_centralCharacter_of_irreducible_localCover σ D L.obj hl.1
  have hscalar := IsKPCharacterLift.scalarPower_of_support hn H c support localChar hζ hH hr
    hc ψ hψ hA D ε η L hl hω hη
  obtain ⟨χ, _, _, hχ⟩ := hl.adjustCentre hn hA κ H c hr
    (twistedSteinberg_torusLaw hA H c hζ hn hH hc ψ hψ)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH) D ε
    (ω := η) (Ω := Ω) hη hε (fun a => (hp a).trans (hscalar a).symm)
  exact ⟨_, hχ⟩

end Langlands.KazhdanPatterson
