import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductIndependence
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseTensor

/-! # One- and two-segment genuine products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Ordering

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- The enumeration of a list whose degree is a specified rank. -/
def KPMultisegmentOrdering.ofListOfDegree
    (l : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) {r : ℕ}
    (h : KPMultisegment.degree (l : KPMultisegment hn hA K H c D ε) = r) :
    KPMultisegmentOrdering.{u, u} hn hA K H c D ε r where
  length := l.length
  segments := l.get
  degree_sum := (KPMultisegmentOrdering.ofList l).degree_sum.trans h

/-- Taking the list of segments recovers the original list. -/
theorem KPMultisegmentOrdering.ofFn_ofListOfDegree
    (l : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) {r : ℕ}
    (h : KPMultisegment.degree (l : KPMultisegment hn hA K H c D ε) = r) :
    List.ofFn (KPMultisegmentOrdering.ofListOfDegree l h).segments = l := List.ofFn_get l

end Ordering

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

include hH hψ in
/-- Equal small-centre scalar products give the same compatible characters. -/
theorem KPMultisegmentOrdering.isCompatible_of_scalarProduct_eq_hilbertFamily {r : ℕ} (hr : 0 < r)
    (d g : Ordering r) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (hd : d.IsCompatible ω)
    (h : ∀ a : Fˣ, d.multisegment.scalarProduct a = g.multisegment.scalarProduct a) :
    g.IsCompatible ω := by
  have hcmp := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hr
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  obtain ⟨m, hm⟩ := hcmp d.cuspidalShape
  obtain ⟨m', hm'⟩ := hcmp g.cuspidalShape
  have hv := (d.isCompatible_iff_scalarProduct (d.length_pos_of_degree_pos hr) m hm
    hskew hrad htorus ω).mp hd
  exact (g.isCompatible_iff_scalarProduct (g.length_pos_of_degree_pos hr) m' hm'
    hskew hrad htorus ω).mpr ⟨hv.1, fun a => (hv.2 a).trans (h a)⟩

set_option maxHeartbeats 600000 in
include hH hψ in
/-- Express an ordered product of two segment representations along the two-block shape
with the two given segments as factors. -/
theorem KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily {r : ℕ} (hr : 0 < r)
    (R : KPSegmentRepresentationChoice hn hA Kₕ H c D ε) (hR : R.IsCoherent)
    (d : Ordering r) (a b : Seg) (hdab : List.ofFn d.segments = [a, b])
    (hs : a.val.degree + b.val.degree = r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (P : Rep r)
    (hP : d.IsProductOf R ω P) :
    let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos hs
    ∃ (X₁ : Rep a.val.degree) (X₂ : Rep b.val.degree)
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => Kₕ (C.size i)) H c)
        (Gₕ r) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
      (τ : KPGenuineLeviSmoothRep.{u, u} (Gₕ r) (D r).topology ε C),
      R a X₁ ∧ R b X₂ ∧ IsGenuineMetaplecticTensorProduct C n (Gₕ r) hn (D r) ε
        (fun i => Kₕ (C.size i)) H c m hA (fun i => D (C.size i)) Nat.zero_lt_two
        (blockPairFamily (T := Rep) a.val.degree_pos b.val.degree_pos hs X₁ X₂) ω τ ∧
      (letI := (D r).topology; Nonempty (P ≅ (Ind C).obj τ)) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos hs
  have hl : d.length = 2 := by simpa using congrArg List.length hdab
  have h₀ : 0 < d.length := by omega
  have h₁ : 1 < d.length := by omega
  have ha : d.segments ⟨0, h₀⟩ = a :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hdab (by rw [List.length_ofFn]; omega))
  have hb : d.segments ⟨1, h₁⟩ = b :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hdab (by rw [List.length_ofFn]; omega))
  obtain ⟨hd, π, hπ, m₀, τ₀, hτ₀, ⟨j⟩⟩ := hP.exists_of_pos hr
  have haSize : d.shape.size ⟨0, h₀⟩ = a.val.degree :=
    congrArg (fun Δ : Seg => Δ.val.degree) ha
  have hbSize : d.shape.size ⟨1, h₁⟩ = b.val.degree :=
    congrArg (fun Δ : Seg => Δ.val.degree) hb
  obtain ⟨X₁, hX₁⟩ := KPGenuineSmoothRep.exists_heq_of_eq
    (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) haSize (π ⟨0, h₀⟩)
  obtain ⟨X₂, hX₂⟩ := KPGenuineSmoothRep.exists_heq_of_eq
    (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) hbSize (π ⟨1, h₁⟩)
  have hR₁ : R a X₁ := hR.of_support_eq (d.segments ⟨0, h₀⟩) a
    (congrArg (fun Δ : Seg => Δ.val.support) ha) (π ⟨0, h₀⟩) X₁ hX₁ (hπ ⟨0, h₀⟩)
  have hR₂ : R b X₂ := hR.of_support_eq (d.segments ⟨1, h₁⟩) b
    (congrArg (fun Δ : Seg => Δ.val.support) hb) (π ⟨1, h₁⟩) X₂ hX₂ (hπ ⟨1, h₁⟩)
  have hshape : d.shape = C :=
    BlockShape.ext_of_size hl fun i => by
      rcases i with ⟨_ | _ | k, hk⟩
      · exact congrArg (fun Δ : Seg => Δ.val.degree) ha
      · exact congrArg (fun Δ : Seg => Δ.val.degree) hb
      · exact absurd hk (by change ¬ k + 2 < d.length; omega)
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr C
  have ht := exists_kpTensor_of_eq_ofPair (hn := hn) (hA := hA) (K := Kₕ) (H := H)
    (c := c) (D := D) (ε := ε) a.val.degree_pos b.val.degree_pos hs hshape hd π X₁ X₂
    (fun i hi => (congr_arg_heq π (Fin.ext hi : i = ⟨0, h₀⟩)).trans hX₁)
    (fun i hi => (congr_arg_heq π (Fin.ext hi : i = ⟨1, h₁⟩)).trans hX₂)
    m₀ m ω τ₀ hτ₀
  obtain ⟨τ, hτ, ⟨k⟩⟩ := ht
  exact ⟨X₁, X₂, m, τ, hR₁, hR₂, hτ, ⟨j ≪≫ k⟩⟩

/-- The one-term enumeration with constant segment family. -/
def KPMultisegmentOrdering.singleton (U : Seg) : Ordering U.val.degree where
  length := 1
  segments := fun _ => U
  degree_sum := by simp

set_option maxHeartbeats 600000 in
include hH hψ in
/-- A segment socle is an ordered product for its singleton enumeration. -/
theorem KPMultisegmentOrdering.singleton_isSocleProduct_hilbertFamily (hone : KPOneBlockProductStatement.{u})
    (U : Seg) (ω : Subgroup.center (Gₕ U.val.degree).Extension →* ℂˣ)
    (Z : Rep U.val.degree) (hZ : IsKPSegmentSocle hn hA Kₕ H c D ε U.val ω Z) :
    (KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε U).IsSocleProduct ω Z := by
  let r := U.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let B := oneBlock r U.val.degree_pos
  obtain ⟨m, hm⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ U.val.degree_pos B
  have hIrr := U.socle_isIrreducible ω Z hZ
  have hω := IsKPSegmentSocle.hasCentralCharacter hn hA Kₕ H c D ε hZ
  let τ := (kpNormalizedJacquet (Gₕ r) (D r) hn ε B).obj Z
  have hτ := isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape
    (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) (hn := hn) (hA := hA)
    U.val.degree_pos B rfl m hm Nat.one_pos (fun _ => Z) Z HEq.rfl hIrr ω hω
  have hOne := kpOneBlockProductProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hone
  obtain ⟨e⟩ := hOne r U.val.degree_pos Z hIrr ω hω m τ hτ
  exact Or.inl ⟨Nat.one_pos, fun _ => Z, fun _ => ⟨ω, hZ⟩, m, τ, hτ, ⟨e.symm⟩⟩

set_option maxHeartbeats 700000 in
include hH hψ in
/-- Construct a segment socle at a character compatible with its singleton enumeration. -/
theorem KPMultisegmentOrdering.exists_singletonSocle_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    (hone : KPOneBlockProductStatement.{u}) (U : Seg) {r : ℕ} (h : U.val.degree = r)
    (g : Ordering r) (hg : List.ofFn g.segments = [U])
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (hω : g.IsCompatible ω) :
    ∃ Z : Rep U.val.degree, IsKPSegmentSocle hn hA Kₕ H c D ε U.val
      (Eq.ndrec (motive := fun s => Subgroup.center (Gₕ s).Extension →* ℂˣ) ω h.symm) Z ∧
      g.IsSocleProduct ω (Eq.ndrec (motive := Rep) Z h) := by
  subst r
  have hg' := KPMultisegmentOrdering.ext_of_ofFn_eq
    (d' := KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε U) hg
  let r := U.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let Δ := U.val
  have hr := Δ.degree_pos
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  obtain ⟨m₀, hm₀⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hr g.cuspidalShape
  have hval := (g.isCompatible_iff_scalarProduct (g.length_pos_of_degree_pos hr) m₀ hm₀
    hskew hrad htorus ω).mp hω
  obtain ⟨m, hm⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hr Δ.shape
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i U.property.1.1
  have hval' (a : Fˣ) :
      (ω ⟨scalarPowerLift (Gₕ r) n a, scalarPowerLift_mem_center (Gₕ r) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
          Δ.shape Δ.factors a i := by
    rw [hval.2 a, KPMultisegmentOrdering.multisegment, hg]
    simpa only [KPMultisegment.scalarProduct, Multiset.map_coe, Multiset.prod_coe,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      (U.segmentScalarProduct_eq_prod_kpBlockScalar a)
  have hex := exists_kpTensor_of_centralCharacter_values (K := Kₕ) (hn := hn) (hA := hA)
    Δ.shape Δ.length_pos hr m hm hskew hrad htorus Δ.factors hirr m ω ⟨hval.1, hval'⟩
  obtain ⟨τ, hτ⟩ := hex
  have hex' := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown n hn hA Kₕ H c D ε
    Δ m ω τ hτ
  obtain ⟨τ', hτ'⟩ := hex'
  have hres := hS F n hζ hn hA H hH c hc ψ hψ D ε Δ U.property.1.1 U.property.1.2
    U.property.2 m ω τ τ' hτ hτ'
  obtain ⟨⟨Z, hSoc, -, -⟩, -⟩ := hres
  have hZ : IsKPSegmentSocle hn hA Kₕ H c D ε Δ ω Z := ⟨m, τ, hτ, hSoc⟩
  have hprod := KPMultisegmentOrdering.singleton_isSocleProduct_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hone U ω Z hZ
  exact ⟨Z, hZ, hg' ▸ hprod⟩

end Langlands.KazhdanPatterson
