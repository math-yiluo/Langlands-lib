import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadStatement

/-! # Existence of the ordered segment products for the Hilbert-pairing family -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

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

local notation "K" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

include hH hψ in
/-- Assuming the segment socle and cosocle theorem, a segment with an irreducible
quasicuspidal base and its reducibility exponent has representations `Z(Δ)_ω` and `L(Δ)_ω`
for a common central character `ω`. -/
theorem KPSegment.exists_socle_head_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    (Δ : KPSegment.{u, u, u} G D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (hexp : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent) :
    ∃ (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
      (Z L : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε),
      IsKPSegmentSocle hn hA K H c D ε Δ ω Z ∧ IsKPSegmentHead hn hA K H c D ε Δ ω L := by
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ Δ.degree_pos Δ.shape
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hup (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  have hdown (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factorsDown i).obj.IsIrreducible :=
    Δ.member_isIrreducible (Δ.length - 1 - (i : ℕ)) hbase
  obtain ⟨ω, hω⟩ := exists_compatible_coveredLeviBlockPowerTensor Δ.shape n (G Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors hup Δ.degree_pos hskew hrad (htorus _) (fun i => htorus _)
  have hω' := (Δ.compatible_factorsDown_iff hbase m (fun _ => rfl) hskew hrad (htorus _) ω).mpr hω
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors hup ω hω
  obtain ⟨τ', hτ'⟩ := exists_isGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factorsDown hdown ω hω'
  obtain ⟨⟨Z, hZ, -, -⟩, ⟨L, hL, -, -⟩⟩ :=
    hS F n hζ hn hA H hH c hc ψ hψ D ε Δ hbase hquasi hexp m ω τ τ' hτ hτ'
  exact ⟨ω, Z, L, ⟨m, τ, hτ, hZ⟩, ⟨m, τ, hτ, hL⟩⟩

include hH hψ in
/-- Assuming the segment socle and cosocle theorem, a cuspidal segment has representations
`Z(Δ)_ω` and `L(Δ)_ω` for a common central character `ω`. -/
theorem KPCuspidalSegment.exists_socle_head_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    ∃ (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
      (Z L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε),
      IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z ∧
        IsKPSegmentHead hn hA K H c D ε Δ.val ω L := by
  obtain ⟨Δ₀, hΔ₀⟩ := Δ
  exact Δ₀.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hΔ₀.1.1 hΔ₀.1.2 hΔ₀.2

include hH hψ in
/-- Assuming the segment socle and cosocle theorem, for every enumeration of positive degree
and every compatible central character `ω`, the ordered product of the representations `Z(Δᵢ)`
exists at `ω`. -/
theorem KPMultisegmentOrdering.exists_socleProduct_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ) (hω : d.IsCompatible ω) :
    ∃ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, d.IsSocleProduct ω P := by
  have hd := d.length_pos_of_degree_pos hr
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hex (i : Fin d.shape.length) :
      ∃ (ωᵢ : Subgroup.center (G (d.shape.size i)).Extension →* ℂˣ)
        (Z : KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε),
        IsKPSegmentSocle hn hA K H c D ε (d.segments i).val ωᵢ Z := by
    obtain ⟨ωᵢ, Z, _, hZ, _⟩ :=
      KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS
        (d.segments i)
    exact ⟨ωᵢ, Z, hZ⟩
  choose ωᵢ π h using hex
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.shape
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.cuspidalShape
  have hirr (i : Fin d.shape.length) :
      letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    KPCuspidalSegment.socle_isIrreducible (d.segments i) (ωᵢ i) (π i) (h i)
  have hval (i : Fin d.shape.length) (a : Fˣ) :=
    KPCuspidalSegment.kpScalarPowerValue_of_socle hcmp hskew hrad htorus (d.segments i) (ωᵢ i)
      (π i) (h i) a
  have hπω := (d.coarse_compatible_iff_isCompatible hd m (fun _ => rfl) m₀ (fun _ => rfl) hskew
    hrad htorus π hirr hval ω).mpr hω
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
    (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π hirr ω hπω
  exact ⟨_, Or.inl ⟨hd, π, fun i => ⟨ωᵢ i, h i⟩, m, τ, hτ, ⟨Iso.refl _⟩⟩⟩

include hH hψ in
/-- Assuming the segment socle and cosocle theorem, for every enumeration of positive degree
and every compatible central character `ω`, the ordered product of the representations `L(Δᵢ)`
exists at `ω`. -/
theorem KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ) (hω : d.IsCompatible ω) :
    ∃ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, d.IsCosocleProduct ω P := by
  have hd := d.length_pos_of_degree_pos hr
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hex (i : Fin d.shape.length) :
      ∃ (ωᵢ : Subgroup.center (G (d.shape.size i)).Extension →* ℂˣ)
        (L : KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε),
        IsKPSegmentHead hn hA K H c D ε (d.segments i).val ωᵢ L := by
    obtain ⟨ωᵢ, _, L, _, hL⟩ :=
      KPCuspidalSegment.exists_socle_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS
        (d.segments i)
    exact ⟨ωᵢ, L, hL⟩
  choose ωᵢ π h using hex
  let m := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.shape
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.cuspidalShape
  have hirr (i : Fin d.shape.length) :
      letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    KPCuspidalSegment.head_isIrreducible (d.segments i) (ωᵢ i) (π i) (h i)
  have hval (i : Fin d.shape.length) (a : Fˣ) :=
    KPCuspidalSegment.kpScalarPowerValue_of_head hcmp hskew hrad htorus (d.segments i) (ωᵢ i)
      (π i) (h i) a
  have hπω := (d.coarse_compatible_iff_isCompatible hd m (fun _ => rfl) m₀ (fun _ => rfl) hskew
    hrad htorus π hirr hval ω).mpr hω
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
    (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π hirr ω hπω
  exact ⟨_, Or.inl ⟨hd, π, fun i => ⟨ωᵢ i, h i⟩, m, τ, hτ, ⟨Iso.refl _⟩⟩⟩

include hH hψ in
/-- Assuming the segment socle and cosocle theorem, for every enumeration of positive degree
and every compatible central character `ω`, both ordered products of the segment
representations exist at `ω`. -/
theorem KPMultisegmentOrdering.exists_products_hilbertFamily (hS : KPSegmentSocleHeadStatement.{u})
    {r : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ) (hω : d.IsCompatible ω) :
    (∃ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, d.IsSocleProduct ω P) ∧
      (∃ Q : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, d.IsCosocleProduct ω Q) :=
  ⟨d.exists_socleProduct_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hr ω hω,
    d.exists_cosocleProduct_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hr ω hω⟩

end Langlands.KazhdanPatterson
