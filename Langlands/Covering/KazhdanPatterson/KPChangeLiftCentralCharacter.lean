import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableLiftExistenceStatement
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Group.GL.OneBlockShape
import Langlands.Representation.Character.CharacterValueTransport

/-! # Changing the compatible central character of a metaplectic lift -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection inl_mul_sectionMap projection_inl)
open Classification (HasScalarCharacter)
open Subgroup (center)

attribute [local instance] trivialCoefficientAction

/-- A smooth twist can be absorbed in the character witnessing essential square-integrability. -/
theorem essentiallySquareIntegrableModuloCenter_twist {E : Type*} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace (E ⧸ center E)]
    [BorelSpace (E ⧸ center E)] (V : SmoothRep ℂ E) (hv : V.IsAdmissible)
    (χ : E →* ℂˣ) (ho : IsOpen (χ.ker : Set E)) (μ : Measure (E ⧸ center E)) [μ.IsHaarMeasure]
    (hs : V.IsEssentiallySquareIntegrableModuloCenter μ) :
    (V.twist χ ho).IsEssentiallySquareIntegrableModuloCenter μ := by
  have hw := (SmoothRep.isAdmissible_twist_iff χ ho V).mpr hv
  rw [SmoothRep.isEssentiallySquareIntegrableModuloCenter_iff_of_isAdmissible _ _ hv] at hs
  rw [SmoothRep.isEssentiallySquareIntegrableModuloCenter_iff_of_isAdmissible _ _ hw]
  obtain ⟨η, hη, hs⟩ := hs
  have hdiv : IsOpen ((η / χ).ker : Set E) := by
    apply Subgroup.isOpen_mono (H₁ := η.ker ⊓ χ.ker) _ (hη.inter ho)
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.mem_ker.mp hx.1,
      MonoidHom.mem_ker.mp hx.2, div_one]
  refine ⟨η / χ, hdiv, ?_⟩
  rw [SmoothRep.twist_representation, SmoothRep.twist_representation, twist_twist,
    show η / χ * χ = η from MonoidHom.ext fun x => by
      rw [MonoidHom.mul_apply, MonoidHom.div_apply, div_mul_cancel]]
  exact hs

section Lift

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (hn : (n : F) ≠ 0)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => K.pointwiseMul (determinantTwist H c)

/-- Twists trivial on the preimage of the determinant-power subgroup preserve the
entire pointwise lift identity. -/
theorem IsKPCharacterLift.twist_of_determinantPower
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (G).Extension V} {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π) (χ : (G).Extension →* ℂˣ)
    (ho : letI := D.topology; IsOpen (χ.ker : Set (G).Extension))
    (hp : ∀ x ∈ determinantPowerPreimage G n, χ x = 1) :
    IsKPCharacterLift hn K H c D ε (twist χ ρ) π := by
  let : TopologicalSpace (G).Extension := D.topology
  let : IsTopologicalGroup (G).Extension := D.isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : T2Space (G).Extension := D.t2Space
  let : LocallyCompactSpace (G).Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace (G).Extension := D.totallyDisconnectedSpace
  obtain ⟨hirr, hg, hi, hadm, ha, hv⟩ := h
  have ht := (isAdmissible_twist_iff χ ρ ho).mpr hadm
  refine ⟨(isIrreducible_twist_iff χ ρ).mpr hirr, ?_, hi, ht, ha, ?_⟩
  · intro a v
    have he : χ (inl G a) = 1 := hp _ (by
      change determinant (projection G (inl G a)) ∈ (powMonoidHom (α := Fˣ) n).range
      rw [projection_inl, map_one]
      exact Subgroup.one_mem _)
    change (χ (inl G a) : ℂ) • ρ (inl G a) v = _
    rw [he, Units.val_one, one_smul, hg]
  · intro x hx
    obtain ⟨a, b, hval, hb, he⟩ := hv x hx
    refine ⟨a, b, ?_, hb, he⟩
    have he' : χ (kpTwistedStarMap hn K H c x) = 1 := hp _ (by
      change determinant (projection G _) ∈ (powMonoidHom (α := Fˣ) n).range
      rw [projection_kpTwistedStarMap, map_pow]
      exact ⟨determinant x, rfl⟩)
    have htw := hval.twist χ ho ht
    rw [he', Units.val_one, one_mul] at htw
    exact htw

end Lift

/-- A genuine lift with the required scalar power actions can be chosen to have any
prescribed genuine central character agreeing with these actions. -/
def KPChangeLiftCentralCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ), 0 < r → ∀ (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let G := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    (∀ a b, H b a = (H a b)⁻¹) → (∀ a, (∀ b, H a b = 1) ↔ ∃ v, v ^ n = a) →
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ωt : center G.Extension →* ℂˣ),
    (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (L : Rep), IsKPCharacterLift hn K H c D ε L.obj.representation π →
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
      (∀ (a : Fˣ) (v : L.obj), L.obj.representation (scalarPowerLift G n a) v =
        (ωt ⟨_, scalarPowerLift_mem_center G n hA a⟩ : ℂ) • v) →
      ∃ M : Rep, M.obj.IsIrreducible ∧
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], M.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        HasScalarCharacter M.obj.representation (center G.Extension).subtype ωt ∧
        IsKPCharacterLift hn K H c D ε M.obj.representation π

/-- Extend the quotient of central characters and twist the given representation. -/
theorem kpChangeLiftCentralCharacter : KPChangeLiftCentralCharacterStatement := by
  intro F _ _ _ _ r hr n _ hn hA K H c G hG hsk hrAd D ε ωt hε
  let : TopologicalSpace G.Extension := D.topology
  let : IsTopologicalGroup G.Extension := D.isTopologicalGroup
  let : MeasurableSpace (G.Extension ⧸ center G.Extension) := borel _
  let : BorelSpace (G.Extension ⧸ center G.Extension) := ⟨rfl⟩
  dsimp only
  intro W _ _ π L hl hs hp
  have hi : L.obj.IsIrreducible := hl.1
  have hadm : L.obj.IsAdmissible := hl.2.2.2.choose
  obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_localCover G D L.obj hi
  have := (Representation.irreducible_iff_isSimpleModule_asModule L.obj.representation).mp hi
  have : Nontrivial L.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.Extension)
    L.obj.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
  let B := CuspidalSupport.LeviAdmissibility.oneBlock r hr
  have hagree (z : center G.Extension) (hz : z.val ∈ powerLeviPreimage B n G) :
      (ωt / ω) z = 1 := by
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n G H c hG hr hsk hn hA hrAd
      z.property (powerLeviPreimage_le_determinantPowerPreimage B n G hz)
    let u : center G.Extension := ⟨inl G z.val.left, G.inl_mem_center _⟩
    let w : center G.Extension := ⟨scalarPowerLift G n b, scalarPowerLift_mem_center G n hA b⟩
    have he : z = u * w := by
      apply Subtype.ext
      change z.val = inl G z.val.left * scalarPowerLift G n b
      rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
    have hu : ωt u = ω u := by
      apply Units.ext
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← hω]
      exact (congrArg (fun q : ℂˣ => (q : ℂ) • v) (hε z.val.left)).trans (L.property _ v).symm
    have hw : ωt w = ω w := by
      apply Units.ext
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← hω]
      exact (hp b v).symm
    rw [MonoidHom.div_apply, div_eq_one, he, map_mul, map_mul, hu, hw]
  obtain ⟨χ, hχ, hdet⟩ := exists_smoothCharacter_extend_center_of_powerLevi B n G H c hG hr
    hsk hn hA hrAd D (ωt / ω) hagree
  have htw := IsKPCharacterLift.twist_of_determinantPower hn K H c D ε hl χ.toMonoidHom
    χ.isOpen_ker hdet
  let M : KPGenuineSmoothRep.{0, 0} G D.topology ε :=
    ⟨L.obj.twist χ.toMonoidHom χ.isOpen_ker, htw.2.1⟩
  refine ⟨M, htw.1, fun μ _ => essentiallySquareIntegrableModuloCenter_twist L.obj hadm
    χ.toMonoidHom χ.isOpen_ker μ (hs μ), ?_, htw⟩
  intro z y
  change (χ.toMonoidHom z.val : ℂ) • L.obj.representation z.val y = (ωt z : ℂ) • y
  rw [hω, smul_smul, ← Units.val_mul, hχ, MonoidHom.div_apply, div_mul_cancel]

end Langlands.KazhdanPatterson
