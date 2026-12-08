import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationReduction
import Langlands.Covering.KazhdanPatterson.KPCuspidalSupportProof
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductProof
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut

/-! # Exhaustion of the genuine irreducibles by multisegment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Orderings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

/-- Every segment in the ordering consists of one position. -/
def KPMultisegmentOrdering.HasLengthOneSegments
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  ∀ i, (d.segments i).val.length = 1

end Orderings

private theorem centralCharacter_eq_of_isSubrepresentation
    {E : Type u} [Group E] [TopologicalSpace E]
    (X Y : SmoothRep.{0, u, u} ℂ E) (hX : X.IsIrreducible) (hXY : X.IsSubrepresentation Y)
    {ω ω' : Subgroup.center E →* ℂˣ}
    (hω : HasScalarCharacter X.representation (Subgroup.center E).subtype ω)
    (hω' : HasScalarCharacter Y.representation (Subgroup.center E).subtype ω') :
    ω = ω' := by
  obtain ⟨f, hf⟩ := hXY
  have hXω' := hω'.of_injective (SmoothRep.hom f) hf
  obtain ⟨x, hx⟩ := FiniteIndexRestriction.exists_ne_zero X.representation hX
  apply MonoidHom.ext
  intro z
  exact Units.ext (smul_left_injective ℂ hx ((hω z x).symm.trans (hXω' z x)))

private theorem base_iso_member_zero
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A]
    {σ : ∀ s, CentralTwoCocycle (GeneralLinear s F) A}
    {D : ∀ s, LocalSplitData (projection (σ s))}
    {ε : FaithfulCoefficientCharacter A}
    (Δ : KPSegment.{u, u, u} σ D ε) (hstart : Δ.start = 0) :
    letI := (D Δ.rank).topology
    Nonempty (Δ.base ≅ Δ.member 0) := by
  let s := Δ.rank
  let _ : TopologicalSpace (σ s).Extension := (D s).topology
  let T := kpRealPowerTwist (inl (σ s)) (projection (σ s)) (D s).continuous_projection
    (projection_inl (σ s)) ε
  have harg : Δ.exponent * ((Δ.start : ℝ) + ((0 : ℕ) : ℝ)) = 0 := by simp [hstart]
  have hm : Δ.member 0 = (T 0).obj Δ.base := congrArg (fun t => (T t).obj Δ.base) harg
  let e := kpRealPowerTwistZeroIso (inl (σ s)) (projection (σ s)) (D s).continuous_projection
    (projection_inl (σ s)) ε Δ.base
  exact ⟨e.symm ≪≫ (eqToIso hm).symm⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

private abbrev HilbertSegment := KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε
private abbrev HilbertOrdering (r : ℕ) := KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r
private abbrev HilbertRep (r : ℕ) := KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε

local notation "Seg" => (HilbertSegment H hn hA c hc ψ D ε)
local notation "Ordering" => (HilbertOrdering H hn hA c hc ψ D ε)
local notation "Rep" => (HilbertRep H hn hA c hc ψ D ε)
local notation "Ind" => (fun {s : ℕ} (C : BlockShape s) => kpNormalizedInduction (Gₕ s) (D s) hn ε C)
local notation "Cast" => (rankCastRep Kₕ H c ε D)

omit [NeZero n] in
private theorem rankCastRep_nonempty_iso {s t : ℕ} (h : s = t) (X Y : Rep s)
    (e : letI := (D s).topology; Nonempty (X ≅ Y)) :
    letI := (D t).topology
    Nonempty (Cast h X ≅ Cast h Y) := by
  subst t
  exact e

set_option maxHeartbeats 45000 in
private theorem weaklyEquivalent_baseCast_of_length_one
    (hcalc : KPProductCalculus hn hA Kₕ H c D ε)
    (a : Seg) (ha : a.val.start = 0) (hl : a.val.length = 1)
    {ω : Subgroup.center (Gₕ a.val.degree).Extension →* ℂˣ}
    {Z : Rep a.val.degree} (hZ : IsKPSegmentSocle hn hA Kₕ H c D ε a.val ω Z) :
    letI := (D a.val.degree).topology
    IsKPWeaklyEquivalent (inl (Gₕ a.val.degree)) (projection (Gₕ a.val.degree))
      (D a.val.degree).continuous_projection (projection_inl (Gₕ a.val.degree)) n hn ε
      (Cast (a.rank_eq_degree_of_length_eq_one hl) a.val.base) Z := by
  let t := a.val.degree
  let _ : TopologicalSpace (Gₕ t).Extension := (D t).topology
  note_term e := base_iso_member_zero a.val ha
  note_term ec := rankCastRep_nonempty_iso H hn hA c hc ψ D ε
    (a.rank_eq_degree_of_length_eq_one hl) a.val.base (a.val.member 0) e
  note_term hw := hcalc.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one a hl hZ
  note_term he := isKPWeaklyEquivalent_of_iso (inl (Gₕ t)) (projection (Gₕ t))
    (D t).continuous_projection (projection_inl (Gₕ t)) n hn ε ec.some
  exact (isKPWeaklyEquivalent_equivalence (inl (Gₕ t)) (projection (Gₕ t))
    (D t).continuous_projection (projection_inl (Gₕ t)) n hn ε).trans he hw

set_option maxHeartbeats 120000 in
include hH hψ in
/-- An irreducible genuine representation of positive rank embeds in a product
of one-position segment socles at its ambient central character. -/
theorem KPMultisegmentOrdering.exists_lengthOneSegments_of_isIrreducible
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    {r : ℕ} (hr : 0 < r) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : Rep r) (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hω : letI := (D r).topology
      HasScalarCharacter X.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω) :
    ∃ d : Ordering r, d.HasLengthOneSegments ∧ d.IsSubrepresentationOfSocleProduct ω X := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  note_term hsupp := (kpCuspidalSupport F r n (Gₕ r) (D r) hn ε).1 X hX
  obtain ⟨B, τ, hτirr, hτcusp, hXI, -⟩ := hsupp
  have hB := CuspidalSupport.length_pos_of_pos B hr
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B
  note_term hτad := leviPreimage_isAdmissible_of_isIrreducible
    (Gₕ r) (D r) hn B τ.obj hτirr
  note_term ht := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    B n (Gₕ r) hn (D r) ε (fun i => Kₕ (B.size i)) H c m hA
    (fun i => D (B.size i)) hB τ hτirr hτad
  obtain ⟨π, ω', hπ, hτ⟩ := ht
  note_term hω' := kpNormalizedInduction_hasCentralCharacter
    (Gₕ r) (D r) hn ε B ω' τ hτ.2.1
  note_term heω := centralCharacter_eq_of_isSubrepresentation
    X.obj ((Ind B).obj τ).obj hX hXI hω hω'
  subst ω'
  have hπcusp (i : Fin B.length) : letI := (D (B.size i)).topology
      IsKPQuasicuspidal (Gₕ (B.size i)) (D (B.size i)) hn (π i).obj.representation := by
    note_term hi := isKPQuasicuspidal_factor_of_kpMetaplecticTensor hn B (Gₕ r) (D r)
      (fun j => Kₕ (B.size j)) H c m (fun j => D (B.size j)) ε hA hB
      π ω τ hτ hτcusp i (hπ i)
    exact_conv hi
  have hExp (i : Fin B.length) : ∃ t,
      IsKPReducibilityExponent hn hA Kₕ H c D ε (B.positive i) (π i) t := by
    note_term hi := (kpTwoCuspidalProduct F n hζ hn hA H hH c hc ψ hψ D ε).2.2
      (B.size i) (B.positive i) (π i) (hπ i) (hπcusp i)
    exact_conv hi
  choose ex hex using hExp
  let d : Ordering r :=
    { length := B.length
      segments := fun i =>
        ⟨⟨B.size i, B.positive i, π i, ex i, 0, 1, Nat.one_pos⟩, ⟨hπ i, hπcusp i⟩, hex i⟩
      degree_sum := by simpa only [KPSegment.degree, Nat.one_mul] using B.sum_eq }
  have hshape : B = d.shape := BlockShape.ext_of_size rfl fun i => (Nat.one_mul (B.size i)).symm
  let α (i : Fin d.length) : Rep (d.shape.size i) := Cast (Nat.one_mul (B.size i)).symm (π i)
  have hα (i : Fin B.length) (j : Fin d.length) (hij : (i : ℕ) = j) : HEq (π i) (α j) := by
    have hi : i = j := Fin.ext hij
    have he := (Sigma.mk.inj_iff.mp
      (congrArg (fun k => (⟨k, π k⟩ : Sigma (fun l : Fin B.length => Rep (B.size l)))) hi)).2
    exact he.trans (heq_rankCastRep Kₕ H c ε D (Nat.one_mul (B.size j)).symm (π j)).symm
  let m' := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.shape
  note_term htrans := exists_kpTensor_of_shape_eq (K := Kₕ) (D := D) (hn := hn) (hA := hA)
    (B := B) (B' := d.shape) hshape hB hB π α hα m m' ω τ hτ
  obtain ⟨τ', hτ', ⟨e⟩⟩ := htrans
  choose Z hZ using fun i : Fin d.length =>
    KPCuspidalSegment.exists_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
      (d.segments i)
  have hcalc := kpProductCalculus hassoc hone F n hζ hn hA H hH c hc ψ hψ D ε
  have hweak : KPBlockwiseWeaklyEquivalent hn Kₕ H c D ε d.shape α Z := by
    intro i
    obtain ⟨ωi, hZi⟩ := hZ i
    note_term hi := weaklyEquivalent_baseCast_of_length_one H hn hA c hc ψ D ε
      hcalc (d.segments i) rfl rfl hZi
    exact_conv hi
  note_term hTensor := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences
    d.shape n (Gₕ r) hn (D r) ε (fun i => Kₕ (d.shape.size i)) H c m' hA
    (fun i => D (d.shape.size i)) hB hweak hτ'
  let Q : Rep r := (Ind d.shape).obj τ'
  have hQ : d.IsProductOf KPCuspidalSegment.IsSocleRepresentation ω Q :=
    Or.inl ⟨hB, Z, hZ, m', τ', hTensor, ⟨Iso.refl _⟩⟩
  have hQ' : d.IsSocleProduct ω Q := by exact_conv hQ
  let e' := (ObjectProperty.ι (genuineSmoothProperty (inl (Gₕ r)) ε)).mapIso e
  exact ⟨d, fun _ => rfl, Q, hQ', hXI.of_iso_right e'⟩

set_option maxHeartbeats 60000 in
include hH hψ in
/-- In positive rank, the Zelevinsky socle realizations exhaust the genuine
irreducibles with their central characters. -/
theorem kpZelevinskySocleExhausts_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u}) (hassoc : KPProductAssociativityStatement.{u})
    (hone : KPOneBlockProductStatement.{u}) (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) (hfac : KPProductConstituentFactorsStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u}) (hmult : KPProductMultiplicityOneStatement.{u})
    {r : ℕ} (hr : 0 < r) :
    KPRealizationExhausts (hn := hn) (hA := hA) (K := Kₕ) (D := D)
      (fun d : Ordering r => d.IsZelevinskySocle) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  intro X ω hX hω
  note_term hstart := KPMultisegmentOrdering.exists_lengthOneSegments_of_isIrreducible
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hr ω X hX hω
  obtain ⟨d₀, -, h₀⟩ := hstart
  note_term hord := KPMultisegmentOrdering.exists_precedenceOrdered_of_isSubrepresentationOfSocleProduct
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo hfac hr ω X hX d₀ h₀
  obtain ⟨d, hd, P, hP, ⟨f, hf⟩⟩ := hord
  note_term hsoc := KPMultisegmentOrdering.exists_irreducibleSocle_of_isSocleProduct_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo hunl hmult hr d hd ω P hP
  obtain ⟨Z, hZ, -, -⟩ := hsoc
  obtain ⟨e⟩ := hZ.nonempty_equiv_of_subrepresentation hX (SmoothRep.hom f) hf
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  note_term hcompat := KPMultisegmentOrdering.IsSocleProduct.isCompatible
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA) hcmp
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hP
  exact ⟨d, hcompat, hd, P, hP, hZ.of_targetEquiv e.symm⟩

end Langlands.KazhdanPatterson
