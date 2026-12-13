import Langlands.Covering.KazhdanPatterson.KPHeadLiftGluing
import Langlands.Covering.KazhdanPatterson.KPSegmentBaseAvoidance

/-! # Lifting the head of a segment starting at zero -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

variable [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hψ

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

/-- Starting with a lift of the cuspidal base to the head of `Δ₀`, each extra covering
position adds `Δ₀.length` positions on the linear side. -/
theorem kpHeadLift_of_length (hFK : KPMetaplecticCorrespondenceStatement)
    (hJac : KPHeadMaximalJacquetLiftStatement) (hExp : KPCuspidalLiftExponentStatement)
    (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement) :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ (D : ∀ s, LocalSplitData (projection (G₀ s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    KPProductCalculus hn hA K₀ H c D ε →
    ∀ (Δ₀ : Segment.{0, 0} T)
      (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ₀.rank)),
      Δ₀.base.IsRepresentedBy A → ∀ ωρ : Fˣ →* ℂˣ,
      HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
      (∀ ζ : rootsOfUnity n F, ωρ ζ ^ Δ₀.length = 1) →
    ∀ (π₀ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₀.degree F)), IsSegmentHead T Δ₀ π₀ →
    ∀ (m : ℕ) (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε),
      S.val.length = m → S.val.start = 0 → ∀ (hr : S.val.rank = Δ₀.degree),
      IsKPCharacterLift hn (K₀ S.val.rank) H c (D S.val.rank) ε
        (letI := (D S.val.rank).topology; S.val.base.obj.representation)
        (π₀.representation.comp (GeneralLinear.reindex (finCongr hr)).toMonoidHom) →
    ∀ (Δ : Segment.{0, 0} T), Δ.base = Δ₀.base → Δ.length = m * Δ₀.length →
    ∀ (h : S.val.degree = Δ.degree) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
      IsSegmentHead T Δ π →
    ∀ (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ) (L : KPFamilyRep K₀ H c ε D S.val.degree),
      IsKPSegmentHead hn hA K₀ H c D ε S.val χ L →
      IsKPCharacterLift hn (K₀ S.val.degree) H c (D S.val.degree) ε
        (letI := (D S.val.degree).topology; L.obj.representation)
        (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) := by
  intro T D ε hcalc Δ₀ A ha ωρ hωρ hpow π₀ hπ₀ m
  note_term hw := (hGL F).2.2.1 Δ₀ A ha ωρ hωρ π₀ hπ₀
  let ω₀ := hw.choose
  note_term hω₀ := hw.choose_spec.1
  have ht₀ (ζ : rootsOfUnity n F) : ω₀ ζ = 1 :=
    (hw.choose_spec.2 n (NeZero.pos n) ζ).trans (hpow ζ)
  refine Nat.rec ?_ (fun q ih => ?_) m
  · intro S hm
    exact False.elim (S.val.length_pos.ne' hm)
  · intro S hm hs hr hx Δ hb hl h π hπ χ L hL
    by_cases hq : q = 0
    · have hlen : S.val.length = 1 := hm.trans (congrArg Nat.succ hq)
      have hd := (S.rank_eq_degree_of_length_eq_one hlen).symm.trans hr
      let Δ' := Δ₀.twist ((n : ℝ) * 0)
      note_term hv := (hGL F).2.2.2.2 Δ'
      let π' := hv.choose
      note_term hπ' := hv.choose_spec
      have he : S.val.exponent * ((S.val.start : ℝ) + (↑(0 : ℕ) : ℝ)) = 0 := by simp [hs]
      note_term hx' := kpSingletonHeadLift hζ hn hA H hH c hc ψ hψ hExp D ε hcalc S hlen
        Δ₀ hr π₀ hπ₀ ω₀ hω₀ ht₀ hx 0 he π' hπ' hd χ L hL
      have hb' : Δ.base = Δ'.base := by simp [Δ', hb]
      have hl' : Δ.length = Δ'.length := by simp [Δ', hl, hq]
      exact IsKPCharacterLift.of_head_data hGL Δ' Δ hb' hl' hd h π' π hπ' hπ hx'
    have hp := Nat.pos_of_ne_zero hq
    have hlt : q < S.val.length := by omega
    let S₁ := S.terminal q hlt
    let S₂ := S.initial q hp
    have hone : S₁.val.length = 1 := by
      change S.val.length - q = 1
      omega
    let t := S₁.val.exponent * ((S₁.val.start : ℝ) + (↑(0 : ℕ) : ℝ))
    let Δ₁ := Δ₀.twist ((n : ℝ) * t)
    let Δ₂ : Segment.{0, 0} T := ⟨Δ₀.base, q * Δ₀.length, Nat.mul_pos hp Δ₀.length_pos⟩
    have h₁ : S₁.val.degree = Δ₁.degree := (S₁.rank_eq_degree_of_length_eq_one hone).symm.trans hr
    have h₂ : S₂.val.degree = Δ₂.degree := by
      change q * S.val.rank = q * Δ₀.length * Δ₀.rank
      exact (congrArg (q * ·) hr).trans (Nat.mul_assoc q Δ₀.length Δ₀.rank).symm
    have hlen : Δ.length = Δ₁.length + Δ₂.length :=
      hl.trans ((Nat.succ_mul q Δ₀.length).trans (Nat.add_comm _ _))
    note_term hv₁ := (hGL F).2.2.2.2 Δ₁
    let π₁ := hv₁.choose
    note_term hπ₁ := hv₁.choose_spec
    note_term hv₂ := (hGL F).2.2.2.2 Δ₂
    let π₂ := hv₂.choose
    note_term hπ₂ := hv₂.choose_spec
    note_term hw₁ := exists_trivial_scalarCharacter_twist (n := n) hGL Δ₀ A ha ωρ hωρ hpow
      ((n : ℝ) * t) π₁ hπ₁
    let ω₁ := hw₁.choose
    note_term hw₂ := (hGL F).2.2.1 Δ₂ A ha ωρ hωρ π₂ hπ₂
    let ω₂ := hw₂.choose
    have ht₂ (ζ : rootsOfUnity n F) : ω₂ ζ = 1 := by
      refine (hw₂.choose_spec.2 n (NeZero.pos n) ζ).trans ?_
      change ωρ ζ ^ (q * Δ₀.length) = 1
      rw [Nat.mul_comm, pow_mul, hpow, one_pow]
    note_term hy₁ := KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ
      D ε kpSegmentSocleHead S₁
    let χ₁ := hy₁.choose
    note_term hz₁ := hy₁.choose_spec.choose_spec
    let L₁ := hz₁.choose
    note_term hL₁ := hz₁.choose_spec.2
    note_term hy₂ := KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ
      D ε kpSegmentSocleHead S₂
    let χ₂ := hy₂.choose
    note_term hz₂ := hy₂.choose_spec.choose_spec
    let L₂ := hz₂.choose
    note_term hL₂ := hz₂.choose_spec.2
    note_term hx₁ := kpSingletonHeadLift hζ hn hA H hH c hc ψ hψ hExp D ε hcalc S₁ hone
      Δ₀ hr π₀ hπ₀ ω₀ hω₀ ht₀ hx t rfl π₁ hπ₁ h₁ χ₁ L₁ hL₁
    note_term hx₂ := ih S₂ rfl hs hr hx Δ₂ rfl rfl h₂ π₂ hπ₂ χ₂ L₂ hL₂
    exact kpHeadLift_of_cut hζ hn hA H hH c hc ψ hψ hFK hJac hGL D ε hcalc S q hp hlt
      Δ Δ₁ Δ₂ hb hlen h h₁ h₂ π π₁ π₂ ω₁ ω₂ hπ hπ₁ hw₁.choose_spec.1 hw₁.choose_spec.2
      hπ₂ hw₂.choose_spec.1 ht₂ χ₁ χ₂ L₁ L₂ hL₁ hL₂ hx₁ hx₂ χ L hL

end Langlands.KazhdanPatterson
