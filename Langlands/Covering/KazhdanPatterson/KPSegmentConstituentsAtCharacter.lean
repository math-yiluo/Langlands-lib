import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep

/-! # Segment constituents with a prescribed compatible central character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

set_option maxHeartbeats 650000 in
/-- The product of member scalars can be read from the actual support. -/
theorem KPCuspidalSegment.segmentScalarProduct_eq_prod_support (A : Seg) (z : Fˣ) :
    segmentScalarProduct z A =
      ∏ x ∈ A.val.support_finite.toFinset, scalarPowerClassValue (fun s => 𝒢 s) D n z x := by
  classical
  unfold segmentScalarProduct
  refine Finset.prod_bij (fun i _ => (A.supportEquiv i).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact A.val.support_finite.mem_toFinset.mpr (A.supportEquiv i).property
  · intro i _ j _ h
    exact A.supportEquiv.injective (Subtype.ext h)
  · intro x hx
    have hmem : x ∈ A.val.support := by simpa only [Set.Finite.mem_toFinset] using hx
    let p : A.val.support := ⟨x, hmem⟩
    exact ⟨A.supportEquiv.symm p, Finset.mem_univ _,
      congrArg Subtype.val (A.supportEquiv.apply_symm_apply p)⟩

private theorem prod_mul_eq_prod_inter_union {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℂ) :
    (∏ x ∈ s, f x) * (∏ x ∈ t, f x) = (∏ x ∈ s ∩ t, f x) * (∏ x ∈ s ∪ t, f x) := by
  rw [mul_comm (∏ x ∈ s ∩ t, f x)]
  exact Finset.prod_union_inter.symm

/-- The two original scalar products multiply to the scalar products of their
intersection and union segments. -/
theorem KPCuspidalSegment.segmentScalarProduct_mul_of_support_inter_union
    {A B J U : Seg} (hJ : J.val.support = A.val.support ∩ B.val.support)
    (hU : U.val.support = A.val.support ∪ B.val.support) (z : Fˣ) :
    segmentScalarProduct z A * segmentScalarProduct z B =
      segmentScalarProduct z J * segmentScalarProduct z U := by
  classical
  have hJ' : J.val.support_finite.toFinset =
      A.val.support_finite.toFinset ∩ B.val.support_finite.toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_inter, ← Set.mem_inter_iff, hJ]
  have hU' : U.val.support_finite.toFinset =
      A.val.support_finite.toFinset ∪ B.val.support_finite.toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, ← Set.mem_union, hU]
  let f := scalarPowerClassValue (fun s => 𝒢 s) D n z
  exact (congrArg₂ (· * ·) (A.segmentScalarProduct_eq_prod_support z)
    (B.segmentScalarProduct_eq_prod_support z)).trans
      ((prod_mul_eq_prod_inter_union A.val.support_finite.toFinset B.val.support_finite.toFinset f).trans
        (congrArg₂ (· * ·)
          ((J.segmentScalarProduct_eq_prod_support z).trans (congrArg (fun s => ∏ x ∈ s, f x) hJ'))
          ((U.segmentScalarProduct_eq_prod_support z).trans (congrArg (fun s => ∏ x ∈ s, f x) hU'))).symm)

/-- With empty intersection the union scalar product is the product of the
two original scalar products. -/
theorem KPCuspidalSegment.segmentScalarProduct_mul_of_support_union_disjoint
    {A B U : Seg} (hU : U.val.support = A.val.support ∪ B.val.support)
    (hJ : A.val.support ∩ B.val.support = ∅) (z : Fˣ) :
    segmentScalarProduct z A * segmentScalarProduct z B = segmentScalarProduct z U := by
  classical
  have hU' : U.val.support_finite.toFinset =
      A.val.support_finite.toFinset ∪ B.val.support_finite.toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, ← Set.mem_union, hU]
  have hdis : Disjoint A.val.support_finite.toFinset B.val.support_finite.toFinset := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hmem : x ∈ A.val.support ∩ B.val.support :=
      ⟨A.val.support_finite.mem_toFinset.mp hx, B.val.support_finite.mem_toFinset.mp hy⟩
    rw [hJ] at hmem
    exact hmem
  rw [A.segmentScalarProduct_eq_prod_support, B.segmentScalarProduct_eq_prod_support,
    U.segmentScalarProduct_eq_prod_support, hU', Finset.prod_union hdis]

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Both constituents of a segment exist at any genuine character whose
values on the canonical scalar power lifts equal the product of member scalars. -/
def KPSegmentConstituentsAtScalarFor : Prop :=
  ∀ (A : Seg) (ω : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ),
    (∀ k, ω ⟨inl (𝒢 A.val.degree) k, (𝒢 A.val.degree).inl_mem_center k⟩ = ε.val k) →
    (∀ z : Fˣ, (ω ⟨scalarPowerLift (𝒢 A.val.degree) n z,
      scalarPowerLift_mem_center (𝒢 A.val.degree) n hA z⟩ : ℂ) = segmentScalarProduct z A) →
    ∃ Z L : 𝓡 A.val.degree, IsKPSegmentSocle hn hA K H c D ε A.val ω Z ∧
      IsKPSegmentHead hn hA K H c D ε A.val ω L

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem KPCuspidalSegment.exists_inducing_tensors_of_scalar
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (A : Seg) (ω : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ)
    (hgen : ∀ k, ω ⟨inl (𝒢 A.val.degree) k, (𝒢 A.val.degree).inl_mem_center k⟩ = ε.val k)
    (hscalar : ∀ z : Fˣ, (ω ⟨scalarPowerLift (𝒢 A.val.degree) n z,
      scalarPowerLift_mem_center (𝒢 A.val.degree) n hA z⟩ : ℂ) = segmentScalarProduct z A) :
    let Δ := A.val
    ∃ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
          (𝒢 Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
        (τ τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 Δ.degree) (D Δ.degree).topology ε Δ.shape),
        IsGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factors ω τ ∧
        IsGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factorsDown ω τ' := by
  let Δ := A.val
  obtain ⟨m, hm⟩ := hcalc.mapData Δ.degree Δ.degree_pos Δ.shape
  have hup (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i A.property.1.1
  have hdown (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factorsDown i).obj.IsIrreducible :=
    Δ.member_isIrreducible (Δ.length - 1 - (i : ℕ)) A.property.1.1
  have hω := (kpBlockTensor_compatible_iff_blockScalar (hn := hn) (hA := hA)
    (K := K) (H := H) (c := c) (D := D) (ε := ε) Δ.shape m hm
    Δ.length_pos Δ.degree_pos Δ.factors hup hcalc.skew hcalc.radical (hcalc.torus Δ.degree) ω).mpr
      ⟨hgen, fun z => (hscalar z).trans (A.segmentScalarProduct_eq_prod_kpBlockScalar z)⟩
  have hω' := (Δ.compatible_factorsDown_iff A.property.1.1 m hm
    hcalc.skew hcalc.radical (hcalc.torus _) ω).mpr hω
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors hup ω hω
  obtain ⟨τ', hτ'⟩ := exists_isGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factorsDown hdown ω hω'
  exact ⟨m, τ, τ', hτ, hτ'⟩

set_option maxHeartbeats 650000 in
private theorem KPSegmentConstituentsAtScalarFor.of_tensors
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hS : ∀ (A : Seg) (ω : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ),
      let Δ := A.val
      ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
          (𝒢 Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
        (τ τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 Δ.degree) (D Δ.degree).topology ε Δ.shape),
        IsGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factors ω τ →
        IsGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factorsDown ω τ' →
        ∃ Z L : 𝓡 Δ.degree, IsKPSegmentSocle hn hA K H c D ε Δ ω Z ∧
          IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    KPSegmentConstituentsAtScalarFor hn hA K H c D ε := by
  intro A ω hgen hscalar
  let t := A.exists_inducing_tensors_of_scalar hcalc ω hgen hscalar
  let m := t.choose
  let τ := t.choose_spec.choose
  let τ' := t.choose_spec.choose_spec.choose
  let hτ := t.choose_spec.choose_spec.choose_spec
  exact hS A ω m τ τ' hτ.1 hτ.2

end Family

section HilbertFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "K₀" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "G₀" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

include hH hψ in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The segment socle and head theorem supplies both constituents at the
given compatible character of the Hilbert-pairing family. -/
theorem KPSegmentSocleHeadStatement.constituentsAtScalarFor (hS : KPSegmentSocleHeadStatement.{u})
    (hcalc : KPProductCalculus hn hA K₀ H c D ε) :
    KPSegmentConstituentsAtScalarFor hn hA K₀ H c D ε := by
  refine KPSegmentConstituentsAtScalarFor.of_tensors hcalc ?_
  intro A ω Δ m τ τ' hτ hτ'
  obtain ⟨⟨Z, hZ, -, -⟩, ⟨L, hL, -, -⟩⟩ :=
    hS F n hζ hn hA H hH c hc ψ hψ D ε Δ A.property.1.1 A.property.1.2 A.property.2 m ω τ τ' hτ hτ'
  exact ⟨Z, L, ⟨m, τ, hτ, hZ⟩, ⟨m, τ, hτ, hL⟩⟩

end HilbertFamily

end Langlands.KazhdanPatterson
