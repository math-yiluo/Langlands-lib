import Langlands.Covering.KazhdanPatterson.KPWeakLinearLiftUniquenessStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentExpansion
import Langlands.Covering.KazhdanPatterson.KPSegmentExtremalTruncation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadLiftTwist
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableStatement
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open GeneralLinear
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
private abbrev weakClassTopology (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F
local notation "T₀" => weakClassTopology F

section General
variable (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A representative of the weak class lifts to an ordinary head with scalar character
trivial on the roots of unity of order dividing `n`. -/
def KPWeakClassHasHead (x : KPWeakClass hn K H c D ε) (Δ : Segment.{0,0} T₀) : Prop :=
  ∃ (r : ℕ) (h : r = Δ.degree) (L : KPGenuineSmoothRep.{0,0} (G r) (D r).topology ε)
    (hi : letI := (D r).topology; L.obj.IsIrreducible)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)) (ω : Fˣ →* ℂˣ),
    kpWeakClassOf hn K H c D ε L hi = x ∧ IsSegmentHead T₀ Δ π ∧
    HasScalarCharacter π.representation scalar ω ∧ (∀ a : rootsOfUnity n F, ω a = 1) ∧
    IsKPCharacterLift hn (K r) H c (D r) ε (letI := (D r).topology; L.obj.representation)
      (π.representation.comp (reindex (finCongr h)).toMonoidHom)

private theorem transport_scalar {Δ : Segment.{0,0} T₀}
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)) (ω : Fˣ →* ℂˣ)
    (hs : JacquetLanglands.IsEssentiallySquareIntegrable π.representation)
    (hω : HasScalarCharacter π.representation scalar ω) {r : ℕ} (h : r = Δ.degree) :
    let ρ := π.representation.comp (reindex (finCongr h)).toMonoidHom
    JacquetLanglands.IsEssentiallySquareIntegrable ρ ∧ HasScalarCharacter ρ scalar ω := by
  subst r
  rw [reindex_finCongr_rfl]
  exact ⟨hs,hω⟩

end General
open scoped NNReal

private theorem twistedHeadScalar {E : AllFieldBZ.LocalFieldPackage.{0}} {T : E.TopologicalData}
    {Δ : Segment.{0,0} T} (s : ℝ) :
    letI := T.topology
    ∀ {π π' : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree E.Carrier)},
      T.IsSegmentHead Δ π → T.IsSegmentHead (Δ.twist s) π' →
      ∀ ω : E.Carrierˣ →* ℂˣ, HasScalarCharacter π.representation scalar ω →
        (∀ ζ : rootsOfUnity n E.Carrier, ω ζ = 1) →
      ∃ χ : E.Carrierˣ →* ℂˣ, HasScalarCharacter π'.representation scalar χ ∧
        ∀ ζ : rootsOfUnity n E.Carrier, χ ζ = 1 := by
  let := T.topology
  intro π π' hπ hπ' ω hω hroot
  obtain ⟨e⟩ := IsSegmentHead.twist_equiv s hπ hπ'
  let ν := T.determinantPowerCharacter Δ.degree s
  refine ⟨ω * ν.comp scalar, ?_, ?_⟩
  · intro a w
    obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective w
    have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (scalar a) v
    rw [Langlands.Classification.hasScalarCharacter_twist ν hω a v, map_smul] at he
    exact he.symm
  · intro ζ
    have h : (T.normalizedAbsUnits ζ.val : ℝ≥0) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, (mem_rootsOfUnity n _).mp ζ.property, map_one]
      rfl
    have he := (pow_left_inj₀ (show (0 : ℝ≥0) ≤ _ from bot_le) zero_le_one (NeZero.ne n)).mp
      (h.trans (one_pow n).symm)
    rw [MonoidHom.mul_apply, hroot, one_mul, MonoidHom.comp_apply]
    apply Units.ext
    dsimp only [ν]
    rw [coe_realPowerCharacter, T.determinantNorm_scalar, Units.val_pow_eq_pow_val, he]
    simp

section Hilbert
variable [CharZero F]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s) (determinantTwist H c))
include hH hψ
set_option maxHeartbeats 800000 in
/-- A lift of the base propagates along the weak line with step the ordinary block length. -/
theorem weakClassAt_hasHead (hexp : KPCuspidalLiftExponentStatement)
    (hs : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (A : KPCuspidalSegment.{0,0} hn hA Kₕ H c D ε)
    (Δ : Segment.{0,0} T₀) (h : A.val.rank = Δ.degree)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F)) (hπ : IsSegmentHead T₀ Δ π)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π.representation scalar ω)
    (ht : ∀ ζ : rootsOfUnity n F, ω ζ = 1)
    (hl : IsKPCharacterLift hn (Kₕ A.val.rank) H c (D A.val.rank) ε
      (letI := (D A.val.rank).topology; A.val.base.obj.representation)
      (π.representation.comp (reindex (finCongr h)).toMonoidHom)) (k : ℤ) :
    KPWeakClassHasHead hn Kₕ H c D ε (A.weakClassAt k) (Δ.twist (k * (Δ.length : ℝ))) := by
  obtain ⟨he, htw⟩ := hexp F n hζ hn hA H hH c hc ψ hψ D ε A.val.rank A.val.rank_pos
    A.val.base A.property.1.1 A.property.1.2 Δ h π hπ ω hω ht hl
  have hk : (n : ℝ) * (A.val.exponent * ((k : ℝ) + (0 : ℕ))) = k * (Δ.length : ℝ) := by
    rw [he _ A.property.2, Nat.cast_zero, add_zero]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  obtain ⟨σ, hσ⟩ := (hs F).2.2.2.2 (Δ.twist (k * (Δ.length : ℝ)))
  obtain ⟨χ,hχ,ht'⟩ := twistedHeadScalar _ hπ hσ ω hω ht
  let B := A.interval k 1 Nat.one_pos
  refine ⟨A.val.rank, h, B.val.member 0, B.val.member_isIrreducible 0 B.property.1.1,
    σ, χ, rfl, hσ, hχ, ht', ?_⟩
  apply htw (A.val.exponent * ((k : ℝ) + (0 : ℕ))) σ
  rw [hk]
  exact hσ


set_option maxHeartbeats 800000 in
/-- The weak class determines the ordinary segment by linear uniqueness and recovery
of a segment from an equivalent model of its head. -/
theorem KPWeakClassHasHead.unique (hu : KPWeakLinearLiftUniquenessStatement)
    (hs : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    {x : KPWeakClass hn Kₕ H c D ε} {Δ Γ : Segment.{0,0} T₀}
    (hΔ : KPWeakClassHasHead hn Kₕ H c D ε x Δ)
    (hΓ : KPWeakClassHasHead hn Kₕ H c D ε x Γ) : Δ = Γ := by
  obtain ⟨r, hr, L, hi, π, ω, rfl, hπ, hχ, ht, hl⟩ := hΔ
  obtain ⟨s, hs', M, hj, σ, ω', he, hσ, hχ', ht', hl'⟩ := hΓ
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.mp he.symm
  have hw := Quotient.exact (eq_of_heq hq)
  have h₁ := transport_scalar (Δ := Δ) π ω ((hs F).2.1 Δ π hπ) hχ hr
  have h₂ := transport_scalar (Δ := Γ) σ ω' ((hs F).2.1 Γ σ hσ) hχ' hs'
  obtain ⟨e⟩ := hu F n hζ hn hA H hH r (hr.symm ▸ Δ.degree_pos) c (hc r) (ψ r) (hψ r) (D r) ε
    L M hw _ _ _ _ ω ω' h₁.1 h₁.2 ht h₂.1 h₂.2 ht' hl hl'
  exact Segment.eq_of_head_equiv hr hs' π σ hπ hσ e

/-- Weak linkage of segments starting at zero forces linkage of the ordinary expansions
if their weak cuspidal lines lift with the specified integral steps. -/
theorem isLinked_expand_of_weaklyLinked (hu : KPWeakLinearLiftUniquenessStatement)
    (hs : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (A B : KPCuspidalSegment.{0,0} hn hA Kₕ H c D ε) (ha : A.val.start = 0) (hb : B.val.start = 0)
    (Δ Γ : Segment.{0,0} T₀)
    (hΔ : ∀ k : ℤ, KPWeakClassHasHead hn Kₕ H c D ε (A.weakClassAt k)
      (Δ.twist (k * (Δ.length : ℝ))))
    (hΓ : ∀ k : ℤ, KPWeakClassHasHead hn Kₕ H c D ε (B.weakClassAt k)
      (Γ.twist (k * (Γ.length : ℝ))))
    (hw : A.IsWeaklyLinked B) :
    (Δ.expand A.val.length A.val.length_pos).IsLinked (Γ.expand B.val.length B.val.length_pos) := by
  have hun : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨k, h, h₁, h₂, h₃, h₄⟩ := (KPCuspidalSegment.isWeaklyLinked_iff_exists_offset hun A B).mp hw
  have h0 := hΓ 0
  simp only [Int.cast_zero, zero_mul, Segment.twist_zero, h 0, zero_add] at h0
  have he := KPWeakClassHasHead.unique hζ H hH hn hA c hc ψ hψ D ε hu hs h0 (hΔ k)
  simp only [ha, hb, zero_add] at h₁ h₂ h₃ h₄
  exact Segment.isLinked_expand_of_offset _ _ k he h₁ h₂ h₃ h₄

end Hilbert
end Langlands.KazhdanPatterson
