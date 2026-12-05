import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseTensor
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadStatement
import Langlands.Covering.KazhdanPatterson.KPTensorCompatibleCharacter
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters

/-! # Inducing data for the constituent formulas of a segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GaloisCohomology (UnitsModPow mem_unitsPow)
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Pairing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- The Hilbert pairing and its inverse are skew-symmetric. -/
theorem kpHilbertPairing_mul_swap (a b : Fˣ) : H a b * H b a = 1 := by
  rcases hH with rfl | rfl
  · exact KTheory.hilbertNormResidue_mul_swap hζ a b
  · simp only [MonoidHom.inv_apply]
    rw [← mul_inv]
    exact (congrArg Inv.inv (KTheory.hilbertNormResidue_mul_swap hζ a b)).trans inv_one

include hA hH in
private theorem kpHilbertPairing_skew_and_radical :
    (∀ a b, H b a = (H a b)⁻¹) ∧ (∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a) := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws.{u} hζ).2.1
      have hqa : q (a : UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply, hA]
  rcases hH with rfl | rfl
  · exact ⟨hskew, hrad⟩
  · refine ⟨fun a b => congrArg Inv.inv (hskew a b), fun a => ?_⟩
    simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a

end Pairing

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hK : ∀ s, K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
include hK in
private theorem steinbergKPCocycle_eq_familyTwist (s : ℕ) :
    steinbergKPCocycle (hc s) (ψ s) n hn hA H c = (K s).pointwiseMul (determinantTwist H c) := by
  have cocycle_ext (σ τ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
      (h : σ.toFun = τ.toFun) : σ = τ := by
    cases σ
    cases τ
    cases h
    rfl
  rw [hK s]
  apply cocycle_ext
  funext p
  obtain ⟨g, h⟩ := p
  simp only [steinbergKPCocycle, CentralTwoCocycle.pointwiseMul_apply,
    powerBruhatKPCocycle_apply, determinantTwist_apply, zpow_zero, mul_one]

include hH hψ hK in
private theorem kpSegment_cover_torusLaw (s : ℕ) (t v : Fin s → Fˣ) :
    (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
      torusPairing H c t v := by
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [← mul_inv, kpHilbertPairing_mul_swap hζ H hH a b, inv_one]
  rw [← steinbergKPCocycle_eq_familyTwist hn hA H c hc ψ K hK]
  exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
    (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v

include hH hψ hK in
/-- For the Steinberg family, compatibility of the ambient central character
with the block-power tensor yields a metaplectic tensor product. -/
private theorem exists_tensor_of_compatible (htensor : KPMetaplecticTensorProductStatement.{u})
    {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (Dr : LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
    (Dᵢ : ∀ i : Fin B.length,
      LocalSplitData (projection (twistedBlockCocycle B (fun i => K (B.size i)) H c i)))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B (fun i => K (B.size i)) H c i).Extension :=
        (Dᵢ i).topology
      GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B (fun i => K (B.size i)) H c i)) ε)
    (hπ : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B (fun i => K (B.size i)) H c i).Extension :=
        (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hω : letI := Dr.topology
      CentralCharacterCompatible
        (coveredLeviAmbientCenter B ((K r).pointwiseMul (determinantTwist H c)))
        (coveredLeviPowerSubgroup B n ((K r).pointwiseMul (determinantTwist H c)))
        (coveredLeviCenterCharacter B ((K r).pointwiseMul (determinantTwist H c)) ω)
        (coveredLeviBlockPowerTensor B n ((K r).pointwiseMul (determinantTwist H c)) hn Dr ε
          (fun i => K (B.size i)) H c m hA Dᵢ hB π).obj.representation) :
    letI := Dr.topology
    ∃ τ : GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε,
      IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn Dr ε
        (fun i => K (B.size i)) H c m hA Dᵢ hB π ω τ := by
  obtain rfl : K = fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0 := funext hK
  let κ (i : Fin B.length) := steinbergKPCocycle (hc (B.size i)) (ψ (B.size i)) n hn hA H 0
  let ExistsTensor (ξ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) : Prop :=
    ∀ (mξ : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) ξ
          (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (Dξ : LocalSplitData (projection ξ)) (ωξ : Subgroup.center ξ.Extension →* ℂˣ),
      letI := Dξ.topology
      CentralCharacterCompatible (coveredLeviAmbientCenter B ξ) (coveredLeviPowerSubgroup B n ξ)
        (coveredLeviCenterCharacter B ξ ωξ)
        (coveredLeviBlockPowerTensor B n ξ hn Dξ ε κ H c mξ hA Dᵢ hB π).obj.representation →
      ∃ τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B ξ) ε,
        IsGenuineMetaplecticTensorProduct B n ξ hn Dξ ε κ H c mξ hA Dᵢ hB π ωξ τ
  have hex : ExistsTensor (steinbergKPCocycle (hc r) (ψ r) n hn hA H c) := by
    intro mξ Dξ ωξ
    exact (htensor F n hζ hn hA H hH c B hB (hc r) (ψ r)
      (fun i => hc (B.size i)) (fun i => ψ (B.size i)) (hψ r) (fun i => hψ (B.size i))
      mξ Dξ Dᵢ ε π hπ ωξ).1.mpr
  have hξ : steinbergKPCocycle (hc r) (ψ r) n hn hA H c =
      (steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c) :=
    steinbergKPCocycle_eq_familyTwist hn hA H c hc ψ
      (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) (fun _ => rfl) r
  rw [hξ] at hex
  exact hex m Dr ω hω

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ hK in
/-- A segment with an irreducible base admits an ascending inducing tensor
for some ambient central character, for any given block comparison. -/
theorem exists_kpSegmentInducingTensor
    (htensor : KPMetaplecticTensorProductStatement.{u})
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hirr : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F)) :
    letI := (D Δ.degree).topology
    ∃ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τ : GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion Δ.shape
          ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factors ω τ := by
  let : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D Δ.degree).topology
  have hπ : ∀ i : Fin Δ.shape.length,
      letI : TopologicalSpace
          (twistedBlockCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c i).Extension :=
        (D (Δ.shape.size i)).topology
      (Δ.factors i).obj.IsIrreducible :=
    fun i => Δ.member_isIrreducible i hirr
  have hskew := (kpHilbertPairing_skew_and_radical hζ hA H hH).1
  have hrad := (kpHilbertPairing_skew_and_radical hζ hA H hH).2
  have hdiag := kpSegment_cover_torusLaw hζ hn hA H hH c hc ψ hψ K hK
  have hω := exists_compatible_coveredLeviBlockPowerTensor Δ.shape n
    ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
    (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors hπ Δ.degree_pos hskew hrad (hdiag Δ.degree)
    (fun i => hdiag (Δ.shape.size i))
  exact ⟨Exists.choose hω, exists_tensor_of_compatible hζ hn hA H hH c hc ψ hψ K hK htensor
    Δ.shape Δ.length_pos m (D Δ.degree) (fun i => D (Δ.shape.size i)) ε
    Δ.factors hπ (Exists.choose hω) (Exists.choose_spec hω)⟩

end Segment

section Constituents

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- If every ascending inducing tensor whose descending tensor exists has an
irreducible subrepresentation in its normalized induction, then every head of
the segment has a socle with the same ambient character. -/
theorem IsKPSegmentHead.exists_kpSegmentSocle
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hsocle : ∀ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
      (τ τ' : letI := (D Δ.degree).topology
        GenuineSmoothRep.{u, u, u}
          (leviPreimageCoefficientInclusion Δ.shape
            ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factors ω τ →
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factorsDown ω τ' →
      letI := (D Δ.degree).topology
      ∃ Z : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
        Classification.IsIrreducibleSocle
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
            (D Δ.degree) hn ε Δ.shape).obj τ).obj.representation
          Z.obj.representation)
    (L : letI := (D Δ.degree).topology
      GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    letI := (D Δ.degree).topology
    ∃ Z : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
      IsKPSegmentSocle hn hA K H c D ε Δ ω Z := by
  obtain ⟨m, τ, hτ, _⟩ := hL
  obtain ⟨τ', hτ'⟩ := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown
    n hn hA K H c D ε Δ m ω τ hτ
  obtain ⟨Z, hZ⟩ := hsocle m τ τ' hτ hτ'
  exact ⟨Z, m, τ, hτ, hZ⟩

/-- An ascending inducing tensor gives a head of the segment at its ambient
character, once the normalized induction of every ascending tensor whose
descending tensor exists has an irreducible quotient. -/
theorem exists_kpSegmentHead_of_tensor
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hhead : ∀ (τ τ' : letI := (D Δ.degree).topology
        GenuineSmoothRep.{u, u, u}
          (leviPreimageCoefficientInclusion Δ.shape
            ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factors ω τ →
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factorsDown ω τ' →
      letI := (D Δ.degree).topology
      ∃ L : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
        Classification.IsIrreducibleHead
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
            (D Δ.degree) hn ε Δ.shape).obj τ).obj.representation
          L.obj.representation)
    (τ : letI := (D Δ.degree).topology
        GenuineSmoothRep.{u, u, u}
          (leviPreimageCoefficientInclusion Δ.shape
            ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factors ω τ) :
    letI := (D Δ.degree).topology
    ∃ L : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
      IsKPSegmentHead hn hA K H c D ε Δ ω L := by
  obtain ⟨τ', hτ'⟩ := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown
    n hn hA K H c D ε Δ m ω τ hτ
  obtain ⟨L, hL⟩ := hhead τ τ' hτ hτ'
  exact ⟨L, m, τ, hτ, hL⟩

/-- A segment has a head for some ambient character when an ascending inducing
tensor exists for the given block comparison and the head formula holds for
every character. -/
theorem exists_kpSegmentHead_of_inducingTensor
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c))
        (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hhead : ∀ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τ τ' : letI := (D Δ.degree).topology
        GenuineSmoothRep.{u, u, u}
          (leviPreimageCoefficientInclusion Δ.shape
            ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factors ω τ →
      IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
        Δ.length_pos Δ.factorsDown ω τ' →
      letI := (D Δ.degree).topology
      ∃ L : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε,
        Classification.IsIrreducibleHead
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
            (D Δ.degree) hn ε Δ.shape).obj τ).obj.representation
          L.obj.representation)
    (hind : letI := (D Δ.degree).topology
      ∃ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (τ : GenuineSmoothRep.{u, u, u}
          (leviPreimageCoefficientInclusion Δ.shape
            ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
        IsGenuineMetaplecticTensorProduct Δ.shape n
          ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factors ω τ) :
    letI := (D Δ.degree).topology
    ∃ (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (L : GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
      IsKPSegmentHead hn hA K H c D ε Δ ω L := by
  obtain ⟨ω, τ, hτ⟩ := hind
  obtain ⟨L, hL⟩ := exists_kpSegmentHead_of_tensor hn hA K H c D ε Δ m ω (hhead ω) τ hτ
  exact ⟨ω, L, hL⟩

end Constituents

end Langlands.KazhdanPatterson
