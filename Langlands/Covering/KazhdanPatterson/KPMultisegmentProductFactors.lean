import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductIndependence
import Langlands.Covering.KazhdanPatterson.KPProductConstituentFactorsStatement
import Langlands.Representation.Category.SubquotientLengthTwo

/-! # Irreducible subrepresentations of regrouped products of segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)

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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

section

variable {H hn hA c ε}

/-- The given representation embeds in a product of the segment socles in the specified order
with central character `ω`. -/
def KPMultisegmentOrdering.IsSubrepresentationOfSocleProduct
    {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {D' : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D' ε r)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D' r).topology ε) :
    Prop :=
  ∃ Q : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D' r).topology ε,
    d.IsSocleProduct ω Q ∧
      letI := (D' r).topology
      X.obj.IsSubrepresentation Q.obj

end

omit [NeZero n] in
/-- The scalar power values of a concatenated family multiply block by block. -/
private theorem prod_kpScalarPowerValue_flatten' {hn : (n : F) ≠ 0}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ} (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i))
    (φ : ∀ (i : Fin C.length) (l : Fin (e i).length),
      KPGenuineSmoothRep.{u, u} ((K ((e i).shape.size l)).pointwiseMul
        (_root_.Langlands.KazhdanPatterson.determinantTwist H c))
        (D ((e i).shape.size l)).topology ε)
    (a : Fˣ) :
    ∏ k : Fin (KPMultisegmentOrdering.flatten C e).length,
        kpScalarPowerValue (φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) a =
      ∏ i, ∏ l, kpScalarPowerValue (φ i l) a :=
  (Fintype.prod_equiv finSigmaFinEquiv.symm _
    (fun q : (i : Fin C.length) × Fin (e i).length => kpScalarPowerValue (φ q.1 q.2) a)
    fun _ => rfl).trans (Fintype.prod_sigma' fun i l => kpScalarPowerValue (φ i l) a)

include hH hψ in
/-- **Irreducible subrepresentations of a regrouped product.** For the Hilbert-pairing family,
let `C` be a block shape of positive rank `r`, let `e i` enumerate segments of total degree the
`i`-th block of `C`, and let `Q` be the ordered product of the segment socles along the
concatenation of the `e i`, for a character `ω`. Under `KPProductConstituentFactorsStatement`,
every irreducible subrepresentation `X` of `Q` embeds in the normalized induction along `C` of a
metaplectic tensor product, for `ω`, of irreducible subquotients `Y i` of ordered products of
segment socles along the `e i`. -/
theorem KPMultisegmentOrdering.exists_factors_of_isSubrepresentation_hilbertFamily
    (hfac : KPProductConstituentFactorsStatement.{u})
    {r : ℕ} (hr : 0 < r) (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε (C.size i))
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (Q : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hQ : (KPMultisegmentOrdering.flatten C e).IsSocleProduct ω Q)
    (X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXQ : letI := (D r).topology; X.obj.IsSubrepresentation Q.obj)
    (mC : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => Kₕ (C.size i)) H c)
      (Gₕ r) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F)) :
    ∃ (Y : ∀ i : Fin C.length,
        KPGenuineSmoothRep.{u, u} (Gₕ (C.size i)) (D (C.size i)).topology ε)
      (τC : KPGenuineLeviSmoothRep.{u, u} (Gₕ r) (D r).topology ε C),
      (∀ i, ∃ (ωi : Subgroup.center (Gₕ (C.size i)).Extension →* ℂˣ)
          (P : KPGenuineSmoothRep.{u, u} (Gₕ (C.size i)) (D (C.size i)).topology ε),
          (e i).IsSocleProduct ωi P ∧
          letI := (D (C.size i)).topology
          (Y i).obj.IsIrreducible ∧ (Y i).obj.IsSubquotient P.obj) ∧
      IsGenuineMetaplecticTensorProduct C n (Gₕ r) hn (D r) ε (fun i => Kₕ (C.size i)) H c mC
        hA (fun i => D (C.size i)) (CuspidalSupport.length_pos_of_pos C hr) Y ω τC ∧
      letI := (D r).topology
      X.obj.IsSubrepresentation ((kpNormalizedInduction (Gₕ r) (D r) hn ε C).obj τC).obj := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hcoh := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hC := CuspidalSupport.length_pos_of_pos C hr
  have hdf := (KPMultisegmentOrdering.flatten C e).length_pos_of_degree_pos hr
  have hgroup (i : Fin C.length) :=
    KPMultisegmentOrdering.exists_isProductOf hcoh (C.positive i) (e i)
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (C.positive i) (e i).shape)
      hskew hrad htorus
  choose ωS P hP using hgroup
  choose hdi φS hφR mS τS hτS hiso using fun i => (hP i).exists_of_pos (C.positive i)
  let S : Geometric.BlockRefinement C := fun i => (e i).shape
  have hφirr (i : Fin C.length) (l : Fin (S i).length) :
      letI := (D ((S i).size l)).topology; (φS i l).obj.IsIrreducible :=
    hcoh.isIrreducible ((e i).segments l) (φS i l) (hφR i l)
  let φ : ∀ k : Fin (KPMultisegmentOrdering.flatten C e).shape.length, KPGenuineSmoothRep.{u, u}
      (Gₕ ((KPMultisegmentOrdering.flatten C e).shape.size k))
      (D ((KPMultisegmentOrdering.flatten C e).shape.size k)).topology ε :=
    fun k => φS (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hφR' (k : Fin (KPMultisegmentOrdering.flatten C e).length) :
      KPCuspidalSegment.IsSocleRepresentation ((KPMultisegmentOrdering.flatten C e).segments k)
        (φ k) :=
    hφR (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  obtain ⟨_, π, hπ, m, τ, hτ, ⟨j⟩⟩ :=
    (((KPMultisegmentOrdering.flatten C e).isSocleProduct_iff_isProductOf ω Q).mp hQ).exists_of_pos
      hr
  have hweak : KPBlockwiseWeaklyEquivalent hn Kₕ H c D ε
      (KPMultisegmentOrdering.flatten C e).shape π φ := fun k =>
    hcoh.weaklyEquivalent ((KPMultisegmentOrdering.flatten C e).segments k) (π k) (φ k) (hπ k)
      (hφR' k)
  have hτφ := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences
    (KPMultisegmentOrdering.flatten C e).shape n (Gₕ r) hn (D r) ε
    (fun k => Kₕ ((KPMultisegmentOrdering.flatten C e).shape.size k)) H c m hA
    (fun k => D ((KPMultisegmentOrdering.flatten C e).shape.size k)) hdf hweak hτ
  have hXI : X.obj.IsSubrepresentation
      ((kpNormalizedInduction (Gₕ r) (D r) hn ε
        (KPMultisegmentOrdering.flatten C e).shape).obj τ).obj :=
    hXQ.of_iso_right ((ObjectProperty.ι _).mapIso j)
  obtain ⟨Y, τC, ⟨hY, hτC⟩, hXC⟩ :=
    (hfac F n hζ hn hA H hH c hc ψ hψ D ε r C hC S hdi φS hφirr mS ωS τS hτS mC hdf m ω τ hτφ
      X hX).1 hXI
  refine ⟨Y, τC, fun i => ⟨ωS i, _, Or.inl ⟨hdi i, φS i, hφR i, mS i, τS i, hτS i, ⟨Iso.refl _⟩⟩,
    hY i⟩, hτC, hXC⟩

include hH hψ in
/-- **Regrouping a subrepresentation of a product.** For the Hilbert-pairing family, let `C` be a
block shape of positive rank `r`, let `e i` enumerate segments of total degree the `i`-th block
of `C`, and let `Y i` be irreducible subrepresentations of ordered products of segment socles
along the `e i`. Under `KPProductAssociativityStatement`, the normalized induction along `C` of a
metaplectic tensor product of the `Y i` for a character `ω` is a subrepresentation of an ordered
product of segment socles along the concatenation of the `e i`, for `ω`. -/
theorem KPMultisegmentOrdering.exists_isSocleProduct_flatten_of_isSubrepresentation_hilbertFamily
    (hassoc : KPProductAssociativityStatement.{u})
    {r : ℕ} (hr : 0 < r) (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε (C.size i))
    (Y : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} (Gₕ (C.size i)) (D (C.size i)).topology ε)
    (hYirr : ∀ i, letI := (D (C.size i)).topology; (Y i).obj.IsIrreducible)
    (ωS : ∀ i, Subgroup.center (Gₕ (C.size i)).Extension →* ℂˣ)
    (P : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} (Gₕ (C.size i)) (D (C.size i)).topology ε)
    (hP : ∀ i, (e i).IsSocleProduct (ωS i) (P i))
    (hYP : ∀ i, letI := (D (C.size i)).topology; (Y i).obj.IsSubrepresentation (P i).obj)
    (mC : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => Kₕ (C.size i)) H c)
      (Gₕ r) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (τC : KPGenuineLeviSmoothRep.{u, u} (Gₕ r) (D r).topology ε C)
    (hτC : IsGenuineMetaplecticTensorProduct C n (Gₕ r) hn (D r) ε (fun i => Kₕ (C.size i)) H c
      mC hA (fun i => D (C.size i)) (CuspidalSupport.length_pos_of_pos C hr) Y ω τC) :
    (KPMultisegmentOrdering.flatten C e).IsSubrepresentationOfSocleProduct ω
      ((kpNormalizedInduction (Gₕ r) (D r) hn ε C).obj τC) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hcoh := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  have hC := CuspidalSupport.length_pos_of_pos C hr
  have hdf := (KPMultisegmentOrdering.flatten C e).length_pos_of_degree_pos hr
  choose hdi φS hφR mS τS hτS hiso using fun i =>
    (((e i).isSocleProduct_iff_isProductOf (ωS i) (P i)).mp (hP i)).exists_of_pos (C.positive i)
  let S : Geometric.BlockRefinement C := fun i => (e i).shape
  have hφirr (i : Fin C.length) (l : Fin (S i).length) :
      letI := (D ((S i).size l)).topology; (φS i l).obj.IsIrreducible :=
    hcoh.isIrreducible ((e i).segments l) (φS i l) (hφR i l)
  let φ : ∀ k : Fin (KPMultisegmentOrdering.flatten C e).shape.length, KPGenuineSmoothRep.{u, u}
      (Gₕ ((KPMultisegmentOrdering.flatten C e).shape.size k))
      (D ((KPMultisegmentOrdering.flatten C e).shape.size k)).topology ε :=
    fun k => φS (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hφR' (k : Fin (KPMultisegmentOrdering.flatten C e).length) :
      KPCuspidalSegment.IsSocleRepresentation ((KPMultisegmentOrdering.flatten C e).segments k)
        (φ k) :=
    hφR (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hφirr' (k : Fin (KPMultisegmentOrdering.flatten C e).shape.length) :
      letI := (D ((KPMultisegmentOrdering.flatten C e).shape.size k)).topology;
        (φ k).obj.IsIrreducible :=
    hφirr (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hYω (i : Fin C.length) :
      letI := (D (C.size i)).topology
      HasScalarCharacter (Y i).obj.representation
        (Subgroup.center (Gₕ (C.size i)).Extension).subtype (ωS i) := by
    let _ : TopologicalSpace (Gₕ (C.size i)).Extension := (D (C.size i)).topology
    obtain ⟨f, hf⟩ := hYP i
    exact Classification.HasScalarCharacter.of_injective
      (((e i).isSocleProduct_iff_isProductOf (ωS i) (P i)).mp (hP i)).hasCentralCharacter
      (SmoothRep.hom f) hf
  have hsvY (i : Fin C.length) (a : Fˣ) :
      kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (Y i) a =
        ∏ l, kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (φS i l) a := by
    obtain ⟨m₀, hm₀⟩ := hcmp (C.positive i) (S i)
    exact (kpScalarPowerValue_eq_character (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
      (Y i) (hYirr i) (ωS i) (hYω i) hA a).trans
      ((kpTensor_centralCharacter_values (hn := hn) (hA := hA) (K := Kₕ)
        (H := H) (c := c) (D := D) (ε := ε)
        (S i) (hdi i) (C.positive i) m₀ hm₀ hskew hrad htorus
        (φS i) (hφirr i) (mS i) (ωS i) (τS i) (hτS i)).2 a)
  have hprod (a : Fˣ) :
      ∏ k, kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (φ k) a =
        ∏ i, kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (Y i) a :=
    (prod_kpScalarPowerValue_flatten' C e φS a).trans
      (Finset.prod_congr rfl fun i _ => (hsvY i a).symm)
  obtain ⟨mB, hmB⟩ := hcmp hr (KPMultisegmentOrdering.flatten C e).shape
  obtain ⟨mC₀, hmC₀⟩ := hcmp hr C
  have hv := kpTensor_centralCharacter_values (hn := hn) (hA := hA) (K := Kₕ)
        (H := H) (c := c) (D := D) (ε := ε)
    C hC hr mC₀ hmC₀ hskew hrad htorus Y hYirr mC ω
    τC hτC
  obtain ⟨τ, hτ⟩ := exists_kpTensor_of_centralCharacter_values (hn := hn) (hA := hA) (K := Kₕ)
        (H := H) (c := c) (D := D) (ε := ε)
    (KPMultisegmentOrdering.flatten C e).shape hdf hr mB hmB hskew hrad htorus φ hφirr' mB ω
    ⟨hv.1, fun a => (hv.2 a).trans (hprod a).symm⟩
  have hYI (i : Fin C.length) :
      letI := (D (C.size i)).topology
      (Y i).obj.IsSubrepresentation
        ((kpNormalizedInduction (Gₕ (C.size i)) (D (C.size i)) hn ε (S i)).obj (τS i)).obj := by
    let _ : TopologicalSpace (Gₕ (C.size i)).Extension := (D (C.size i)).topology
    exact (hYP i).of_iso_right ((ObjectProperty.ι _).mapIso (hiso i).some)
  have hsub := (hassoc F n hζ hn hA H hH c hc ψ hψ D ε r C hC S hdi φS hφirr Y hYirr mS ωS τS
    hτS mC hdf mB ω τC τ hτC hτ).1 hYI
  exact ⟨_, Or.inl ⟨hdf, φ, hφR', mB, τ, hτ, ⟨Iso.refl _⟩⟩, hsub⟩

end Langlands.KazhdanPatterson
