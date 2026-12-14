import Langlands.Covering.KazhdanPatterson.KPMeticSegmentRealizationStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadPeeling
import Langlands.Covering.KazhdanPatterson.KPCuspidalHeadCriterion
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars

open CategoryTheory MeasureTheory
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
private abbrev meticRealizationTopology (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
  LocalFieldData.ofInstances F
local notation "T₀" => meticRealizationTopology F

private theorem block_length (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (Δ : Segment.{0,0} T₀) (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F))
    (hπ : IsSegmentHead T₀ Δ π) (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π.representation scalar ω)
    (ht : ∀ a : rootsOfUnity n F, ω a = 1)
    (B : SupercuspidalRep.{0,0} (F := F) (n := Δ.rank)) (hB : Δ.base.IsRepresentedBy B)
    (χ : Fˣ →* ℂˣ) (hχ : HasScalarCharacter B.obj.representation scalar χ) :
    let s := orderOf (χ.comp (rootsOfUnity n F).subtype)
    0 < s ∧ ∃ m : ℕ, 0 < m ∧ m * s = Δ.length := by
  intro s
  obtain ⟨ω', hω', hpow⟩ := (hGL F).2.2.1 Δ B hB χ hχ π hπ
  have he := eq_of_hasScalarCharacter hπ.choose_spec.2.1 hω' hω
  have hd : s ∣ Δ.length := by
    apply (scalarOrder_dvd_iff n χ Δ.length).mpr
    intro a
    rw [← hpow n (NeZero.pos n) a, he, ht]
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < s * m := hm ▸ Δ.length_pos
  exact ⟨Nat.pos_of_mul_pos_right hpos, m, Nat.pos_of_mul_pos_left hpos,
    (Nat.mul_comm m s).trans hm.symm⟩

section General
variable (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

omit [NeZero n] in
private theorem make_block (δ : Segment.{0,0} T₀) (m : ℕ) (hm' : 0 < m)
    (σ : SmoothRep.{0,0,0} ℂ (GeneralLinear δ.degree F)) (η : Fˣ →* ℂˣ)
    (hσ : IsSegmentHead T₀ δ σ) (hη : HasScalarCharacter σ.representation scalar η)
    (ht : ∀ a : rootsOfUnity n F, η a = 1)
    (L : KPGenuineSmoothRep.{0,0} (G δ.degree) (D δ.degree).topology ε)
    (hi : letI := (D δ.degree).topology; L.obj.IsIrreducible)
    (hq : letI := (D δ.degree).topology; IsKPQuasicuspidal (G δ.degree) (D δ.degree) hn L.obj.representation)
    (hl : letI := (D δ.degree).topology; IsKPCharacterLift hn (K δ.degree) H c (D δ.degree) ε
      L.obj.representation σ.representation)
    (hex : ∃ t, IsKPReducibilityExponent hn hA K H c D ε δ.degree_pos L t) :
    ∃ (A : KPCuspidalSegment.{0,0} hn hA K H c D ε) (h₁ : A.val.rank = δ.degree)
      (σ : SmoothRep.{0,0,0} ℂ (GeneralLinear δ.degree F)) (η : Fˣ →* ℂˣ),
      A.val.start = 0 ∧ A.val.length = m ∧ IsSegmentHead T₀ δ σ ∧
      HasScalarCharacter σ.representation scalar η ∧ (∀ a : rootsOfUnity n F, η a = 1) ∧
      IsKPCharacterLift hn (K A.val.rank) H c (D A.val.rank) ε
        (letI := (D A.val.rank).topology; A.val.base.obj.representation)
        (σ.representation.comp (reindex (finCongr h₁)).toMonoidHom) := by
  have hl' : IsKPCharacterLift hn (K δ.degree) H c (D δ.degree) ε
      (letI := (D δ.degree).topology; L.obj.representation)
      (σ.representation.comp (reindex (finCongr (rfl : δ.degree = δ.degree))).toMonoidHom) := by
    rw [reindex_finCongr_rfl]
    exact hl
  let A : KPCuspidalSegment.{0,0} hn hA K H c D ε :=
    ⟨⟨δ.degree, δ.degree_pos, L, hex.choose, 0, m, hm'⟩, ⟨hi, hq⟩, hex.choose_spec⟩
  exact ⟨A, rfl, σ, η, rfl, rfl, hσ, hη, ht, hl'⟩

end General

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
local notation "Gₕ" s:max => CentralTwoCocycle.pointwiseMul (Kₕ s) (determinantTwist H c)
include hH hψ

omit [CharZero F] in
private theorem kpMeticFactor_of_head (hess : KPSegmentEssentialSquareIntegrabilityStatement.{0})
    (A : KPCuspidalSegment.{0,0} hn hA Kₕ H c D ε)
    (χ : Subgroup.center (Gₕ A.val.degree).Extension →* ℂˣ)
    (Q : KPGenuineSmoothRep.{0,0} (Gₕ A.val.degree) (D A.val.degree).topology ε)
    (hQ : IsKPSegmentHead hn hA Kₕ H c D ε A.val χ Q) :
    KPMeticFactor (Gₕ A.val.degree) (D A.val.degree) ε Q := by
  let := (D A.val.degree).topology
  let := (D A.val.degree).isTopologicalGroup
  exact ⟨hQ.isIrreducible, fun μ _ => hess F n hζ hn hA H hH c hc ψ hψ D ε A μ χ Q hQ⟩

private theorem block_segment (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement)
    (hm : KPMetaplecticCorrespondenceStatement) (hcorr : KPSegmentHeadCorrespondenceStatement)
    (htwo : KPTwoCuspidalProductStatement.{0}) (δ : Segment.{0,0} T₀)
    (B : SupercuspidalRep.{0,0} (F := F) (n := δ.rank)) (hB : δ.base.IsRepresentedBy B)
    (χ : Fˣ →* ℂˣ) (hχ : HasScalarCharacter B.obj.representation scalar χ)
    (hs : orderOf (χ.comp (rootsOfUnity n F).subtype) = δ.length) (m : ℕ) (hm' : 0 < m) :
    ∃ (A : KPCuspidalSegment.{0,0} hn hA Kₕ H c D ε) (h₁ : A.val.rank = δ.degree)
      (σ : SmoothRep.{0,0,0} ℂ (GeneralLinear δ.degree F)) (η : Fˣ →* ℂˣ),
      A.val.start = 0 ∧ A.val.length = m ∧ IsSegmentHead T₀ δ σ ∧
      HasScalarCharacter σ.representation scalar η ∧ (∀ a : rootsOfUnity n F, η a = 1) ∧
      IsKPCharacterLift hn (Kₕ A.val.rank) H c (D A.val.rank) ε
        (letI := (D A.val.rank).topology; A.val.base.obj.representation)
        (σ.representation.comp (reindex (finCongr h₁)).toMonoidHom) := by
  let σ := ((hGL F).2.2.2.2 δ).choose
  have hσ := ((hGL F).2.2.2.2 δ).choose_spec
  have scalarEx := (hGL F).2.2.1 δ B hB χ hχ σ hσ
  let η := scalarEx.choose
  have hη := scalarEx.choose_spec.1
  have hp := scalarEx.choose_spec.2
  have ht (a : rootsOfUnity n F) : η a = 1 :=
    (hp n (NeZero.pos n) a).trans ((scalarOrder_dvd_iff n χ δ.length).mp (dvd_of_eq hs) a)
  let := (D δ.degree).topology
  have hL := exists_kpMeticFactor hζ H hH hn hA c hc ψ hψ D ε hm δ.degree_pos σ.representation η
    hσ.choose_spec.2.1 ((hGL F).2.1 δ σ hσ) hη ht
  let L := hL.choose
  have hi := hL.choose_spec.1.1
  have hl := hL.choose_spec.2
  have hq := ((hcorr F n hζ hn hA H hH c hc ψ hψ D ε).1 δ B hB χ hχ σ hσ η hη ht).2.1
    hs L hL.choose_spec.1 hl
  have hex : ∃ t, IsKPReducibilityExponent hn hA Kₕ H c D ε δ.degree_pos L t :=
    (htwo F n hζ hn hA H hH c hc ψ hψ D ε).2.2 δ.degree δ.degree_pos L hi hq
  exact make_block hn hA Kₕ H c D ε δ m hm' σ η hσ hη ht L hi hq hl hex

end Hilbert

private theorem expansion_eq (Δ : Segment.{0,0} T₀) (s : ℕ) (hs : 0 < s)
    (l : ℕ) (hl : 0 < l) (he : l * s = Δ.length) :
    let δ : Segment.{0,0} T₀ := ⟨Δ.base, s, hs⟩
    Δ = δ.expand l hl := by
  cases Δ
  simp only [AllFieldBZ.LocalFieldPackage.TopologicalData.Segment.expand, he]

/-- The order on the roots of unity gives the ordinary block length, and the
covered segment is built from a cuspidal lift of its head. -/
theorem kpMeticSegmentRealization : KPMeticSegmentRealizationStatement := by
  intro hGL hm hu hcorr hexp htwo hess F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T
    r P hP V _ _ ρ ω hi hs hω ht hl Δ h π hπ e
  let B := hπ.choose
  have hB := hπ.choose_spec.1
  have hsc := AllFieldBZ.Classification.SegmentFullJacquet.exists_hasScalarCharacter T B
  let χ := hsc.choose
  have hχ := hsc.choose_spec
  have hωπ := meticScalar_of_reindexed_equiv ρ ω hω Δ h π e
  let s := orderOf (χ.comp (rootsOfUnity n F).subtype)
  have hlen := block_length hGL Δ π hπ ω hωπ ht B hB χ hχ
  let δ : Segment.{0,0} T := ⟨Δ.base, s, hlen.1⟩
  let m := hlen.2.choose
  have hex := block_segment hζ H hH hn hA c hc ψ hψ D ε hGL hm hcorr htwo δ B hB χ hχ
    rfl m hlen.2.choose_spec.1
  let A := hex.choose
  let h₁ := hex.choose_spec.choose
  let σ := hex.choose_spec.choose_spec.choose
  let η := hex.choose_spec.choose_spec.choose_spec.choose
  have ha := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hz : A.val.start = 0 := ha.1
  have hm' : A.val.length = m := ha.2.1
  have hσ : IsSegmentHead T δ σ := ha.2.2.1
  have hη : HasScalarCharacter σ.representation scalar η := ha.2.2.2.1
  have htr : ∀ a : rootsOfUnity n F, η a = 1 := ha.2.2.2.2.1
  have hbase := ha.2.2.2.2.2
  have he : A.val.length * s = Δ.length :=
    (congrArg (· * s) hm').trans hlen.2.choose_spec.2
  have hΔ := expansion_eq Δ s hlen.1 A.val.length A.val.length_pos he
  have h₂ : A.val.degree = Δ.degree :=
    (congrArg (A.val.length * ·) h₁).trans
      ((δ.expand_degree A.val.length A.val.length_pos).symm.trans (congrArg _ hΔ.symm))
  have hcos := ((hcorr F n hζ hn hA H hH c hc ψ hψ D ε).1 Δ B hB χ hχ π hπ ω hωπ ht).2.2
    hlen.1 A hz he h₁ h₂ σ hσ hbase
  have hw := weakClassAt_hasHead hζ H hH hn hA c hc ψ hψ D ε hexp hGL A δ h₁ σ hσ η hη htr hbase
  have hcompat := KPMeticFactor.compatible hζ H hH hn hA c hc ψ hψ D ε hm hu
    (h.symm ▸ Δ.degree_pos) P hP ρ ω hi hs hω ht hl
  exact ⟨A, KPMeticSegmentMatch.of_cosocle hn hA K H c D ε A
    (kpMeticFactor_of_head hζ H hH hn hA c hc ψ hψ D ε hess A)
    (h₂.trans h.symm) hz P ρ ω hcompat Δ π h₂ h e hcos δ hΔ hw⟩

end Langlands.KazhdanPatterson
