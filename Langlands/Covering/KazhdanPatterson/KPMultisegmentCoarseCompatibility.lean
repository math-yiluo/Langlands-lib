import Langlands.Covering.KazhdanPatterson.KPMultisegmentScalarCompatibility
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Mathlib.Data.Fin.Rev

/-! # Compatibility on the segment Levi and its cuspidal refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

omit [NeZero n] in
/-- The scalar by which the lift of `a ^ n I` acts on a genuine representation of the
rank-`s` Kazhdan–Patterson cover, read off from its isomorphism class. It is zero when the
carrier is zero or the lift does not act by a scalar. -/
def kpScalarPowerValue {s : ℕ}
    (X : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
    (a : Fˣ) : ℂ :=
  letI : TopologicalSpace (G s).Extension := (D s).topology
  scalarPowerClassValue G D n a ⟨s, X.obj.isoClass⟩

omit [NeZero n] in
/-- The block scalars of a family are the scalar power values of its factors. -/
theorem kpBlockScalar_eq_kpScalarPowerValue {r : ℕ} (B : BlockShape r)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε) (a : Fˣ) (i : Fin B.length) :
    kpBlockScalar B π a i = kpScalarPowerValue (π i) a := rfl

omit [NeZero n] in
/-- On an irreducible representation with a central character `ω`, the scalar power value
at `a` is the value of `ω` at the lift of `a ^ n I`. -/
theorem kpScalarPowerValue_eq_character {s : ℕ}
    (X : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
    (hX : letI := (D s).topology; X.obj.IsIrreducible)
    (ω : Subgroup.center (G s).Extension →* ℂˣ)
    (hω : letI := (D s).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G s).Extension).subtype ω)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (a : Fˣ) :
    kpScalarPowerValue X a =
      (ω ⟨scalarPowerLift (G s) n a, scalarPowerLift_mem_center (G s) n hA a⟩ : ℂ) := by
  let : TopologicalSpace (G s).Extension := (D s).topology
  let := hX
  let : Nontrivial X.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G s).Extension)
    X.obj.representation.asModule
  exact scalarPowerClassValue_eq G D n s a X.obj _
    (hω ⟨scalarPowerLift (G s) n a, scalarPowerLift_mem_center (G s) n hA a⟩)

omit [NeZero n] in
/-- The segment scalar product is the product of the block scalars of the ascending
members on the segment Levi. -/
theorem KPCuspidalSegment.segmentScalarProduct_eq_prod_kpBlockScalar
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : Fˣ) :
    segmentScalarProduct a Δ = ∏ i, kpBlockScalar Δ.val.shape Δ.val.factors a i := rfl

omit [NeZero n] in
/-- On a segment Levi, the product of the block scalars of the descending members equals
that of the ascending members. -/
theorem KPSegment.prod_kpBlockScalar_factorsDown
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (a : Fˣ) :
    ∏ i, kpBlockScalar Δ.shape Δ.factorsDown a i =
      ∏ i, kpBlockScalar Δ.shape Δ.factors a i := by
  let g : ℕ → ℂ := fun k => kpScalarPowerValue (Δ.member k) a
  change (∏ i : Fin Δ.length, g (Δ.length - 1 - i)) = ∏ i : Fin Δ.length, g i
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => congrArg g ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

/-- On a segment Levi with an identity comparison cochain and an irreducible base, a
character of the ambient centre is compatible with the block tensor of the descending
members exactly when it is compatible with the block tensor of the ascending members. -/
theorem KPSegment.compatible_factorsDown_iff
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin Δ.degree → Fˣ,
      G Δ.degree (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ) :
    letI : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
    CentralCharacterCompatible (coveredLeviAmbientCenter Δ.shape (G Δ.degree))
        (coveredLeviPowerSubgroup Δ.shape n (G Δ.degree))
        (coveredLeviCenterCharacter Δ.shape (G Δ.degree) ω)
        (coveredLeviBlockPowerTensor Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factorsDown).obj.representation ↔
      CentralCharacterCompatible (coveredLeviAmbientCenter Δ.shape (G Δ.degree))
        (coveredLeviPowerSubgroup Δ.shape n (G Δ.degree))
        (coveredLeviCenterCharacter Δ.shape (G Δ.degree) ω)
        (coveredLeviBlockPowerTensor Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
          (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
          Δ.length_pos Δ.factors).obj.representation := by
  have hdown (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factorsDown i).obj.IsIrreducible :=
    Δ.member_isIrreducible (Δ.length - 1 - (i : ℕ)) hbase
  have hup (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  refine (kpBlockTensor_compatible_iff_blockScalar Δ.shape m hm Δ.length_pos Δ.degree_pos
    Δ.factorsDown hdown hskew hrad hσ ω).trans (Iff.trans ?_
    (kpBlockTensor_compatible_iff_blockScalar Δ.shape m hm Δ.length_pos Δ.degree_pos
      Δ.factors hup hskew hrad hσ ω).symm)
  exact and_congr_right fun _ => forall_congr' fun a =>
    ⟨fun h => h.trans (Δ.prod_kpBlockScalar_factorsDown a),
      fun h => h.trans (Δ.prod_kpBlockScalar_factorsDown a).symm⟩

/-- If a metaplectic tensor product of the ascending members of a segment with an
irreducible base has central character `ω`, then the value of `ω` at the lift of `a ^ n I`
is the product of the block scalars of the members. -/
theorem KPSegment.character_eq_prod_kpBlockScalar
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m m' : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin Δ.degree → Fˣ,
      G Δ.degree (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε Δ.shape)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m' hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ) (a : Fˣ) :
    (ω ⟨scalarPowerLift (G Δ.degree) n a, scalarPowerLift_mem_center (G Δ.degree) n hA a⟩ : ℂ) =
      ∏ i, kpBlockScalar Δ.shape Δ.factors a i := by
  have hirr (i : Fin Δ.shape.length) :
      letI := (D (Δ.shape.size i)).topology; (Δ.factors i).obj.IsIrreducible :=
    Δ.member_isIrreducible i hbase
  have ht := (isGenuineMetaplecticTensorProduct_iff_of_comparison Δ.shape n (G Δ.degree) hn
    (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m' m hA (fun i => D (Δ.shape.size i))
    Δ.length_pos Δ.factors ω τ).mp hτ
  exact ((kpBlockTensor_compatible_iff_blockScalar Δ.shape m hm Δ.length_pos Δ.degree_pos
    Δ.factors hirr hskew hrad hσ ω).mp
    (centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn
      (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i))
      Δ.length_pos Δ.factors hirr ω τ ht)).2 a

/-- The scalar power value of the socle `Z(Δ)` of a segment with an irreducible base is
the product of the block scalars of the members. -/
theorem KPSegment.kpScalarPowerValue_of_socle
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin Δ.degree → Fˣ,
      G Δ.degree (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) (a : Fˣ) :
    kpScalarPowerValue Z a = ∏ i, kpBlockScalar Δ.shape Δ.factors a i := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m', τ, hτ, hirr, j, hj, -⟩ := hZ
  have hP := kpInduced_hasCentralCharacter (hn := hn) ω
    ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ) τ hτ.2.1
    ⟨Iso.refl _⟩
  exact (kpScalarPowerValue_eq_character Z hirr ω (hP.of_injective j hj) hA a).trans
    (Δ.character_eq_prod_kpBlockScalar hbase m m' hm hskew hrad hσ ω τ hτ a)

/-- The scalar power value of the cosocle `L(Δ)` of a segment with an irreducible base is
the product of the block scalars of the members. -/
theorem KPSegment.kpScalarPowerValue_of_head
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
      (G Δ.degree) (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin Δ.degree → Fˣ,
      G Δ.degree (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) (a : Fˣ) :
    kpScalarPowerValue L a = ∏ i, kpBlockScalar Δ.shape Δ.factors a i := by
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨m', τ, hτ, hirr, q, hq, -⟩ := hL
  have hP := kpInduced_hasCentralCharacter (hn := hn) ω
    ((kpNormalizedInduction (G Δ.degree) (D Δ.degree) hn ε Δ.shape).obj τ) τ hτ.2.1
    ⟨Iso.refl _⟩
  exact (kpScalarPowerValue_eq_character L hirr ω (hP.of_surjective q hq) hA a).trans
    (Δ.character_eq_prod_kpBlockScalar hbase m m' hm hskew hrad hσ ω τ hτ a)


/-! ### Cuspidal segments and multisegments -/

omit [NeZero n] in
/-- A representation `Z(Δ)` of a cuspidal segment is irreducible. -/
theorem KPCuspidalSegment.socle_isIrreducible (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    letI := (D Δ.val.degree).topology; Z.obj.IsIrreducible := by
  obtain ⟨_, _, _, h⟩ := hZ
  exact h.1

omit [NeZero n] in
/-- A representation `L(Δ)` of a cuspidal segment is irreducible. -/
theorem KPCuspidalSegment.head_isIrreducible (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L) :
    letI := (D Δ.val.degree).topology; L.obj.IsIrreducible := by
  obtain ⟨_, _, _, h⟩ := hL
  exact h.1

/-- For a cuspidal segment `Δ`, the scalar power value of `Z(Δ)` is the segment scalar product,
provided every block shape of positive rank admits a comparison with identity cochain. -/
theorem KPCuspidalSegment.kpScalarPowerValue_of_socle
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) (a : Fˣ) :
    kpScalarPowerValue Z a = segmentScalarProduct a Δ := by
  obtain ⟨Δ₀, hΔ₀⟩ := Δ
  obtain ⟨m, hm⟩ := hcmp Δ₀.degree_pos Δ₀.shape
  exact Δ₀.kpScalarPowerValue_of_socle hΔ₀.1.1 m hm hskew hrad (htorus _) ω Z hZ a

/-- For a cuspidal segment `Δ`, the scalar power value of `L(Δ)` is the segment scalar product,
provided every block shape of positive rank admits a comparison with identity cochain. -/
theorem KPCuspidalSegment.kpScalarPowerValue_of_head
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L) (a : Fˣ) :
    kpScalarPowerValue L a = segmentScalarProduct a Δ := by
  obtain ⟨Δ₀, hΔ₀⟩ := Δ
  obtain ⟨m, hm⟩ := hcmp Δ₀.degree_pos Δ₀.shape
  exact Δ₀.kpScalarPowerValue_of_head hΔ₀.1.1 m hm hskew hrad (htorus _) ω L hL a

omit [NeZero n] in
/-- A nonempty enumeration has positive total degree. -/
theorem KPMultisegmentOrdering.pos_of_length_pos
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length) : 0 < r := by
  have hle : d.shape.size ⟨0, hd⟩ ≤ ∑ j, d.shape.size j :=
    Finset.single_le_sum (f := d.shape.size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [d.shape.sum_eq] at hle
  exact lt_of_lt_of_le (d.shape.positive _) hle

omit [NeZero n] in
/-- If the scalar power value of each factor is the scalar product of the corresponding
segment, the product of the block scalars on the segment shape is the multisegment scalar
product. -/
theorem KPMultisegmentOrdering.prod_kpBlockScalar_shape
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (π : ∀ i : Fin d.shape.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hπ : ∀ i a, kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i)) (a : Fˣ) :
    ∏ i, kpBlockScalar d.shape π a i = d.multisegment.scalarProduct a := by
  calc
    _ = ∏ i : Fin d.length, segmentScalarProduct a (d.segments i) :=
      Finset.prod_congr rfl fun i _ => hπ i a
    _ = _ := by
      simp only [KPMultisegment.scalarProduct, KPMultisegmentOrdering.multisegment,
        Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- For a nonempty enumeration and irreducible factors whose scalar power values are the
segment scalar products, compatibility with the block tensor on the segment shape is
compatibility of the enumeration. -/
theorem KPMultisegmentOrdering.coarse_compatible_iff_isCompatible
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (π : ∀ i : Fin d.shape.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hirr : ∀ i, letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible)
    (hπ : ∀ i a, kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i))
    (ω : Subgroup.center (G r).Extension →* ℂˣ) :
    letI : TopologicalSpace (G r).Extension := (D r).topology
    CentralCharacterCompatible (coveredLeviAmbientCenter d.shape (G r))
        (coveredLeviPowerSubgroup d.shape n (G r)) (coveredLeviCenterCharacter d.shape (G r) ω)
        (coveredLeviBlockPowerTensor d.shape n (G r) hn (D r) ε
          (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd
          π).obj.representation ↔
      d.IsCompatible ω := by
  refine (kpBlockTensor_compatible_iff_blockScalar d.shape m hm hd (d.pos_of_length_pos hd) π
    hirr hskew hrad (htorus r) ω).trans (Iff.trans ?_
    (d.isCompatible_iff_scalarProduct hd m₀ hm₀ hskew hrad htorus ω).symm)
  exact and_congr_right fun _ => forall_congr' fun a =>
    ⟨fun h => h.trans (d.prod_kpBlockScalar_shape π hπ a),
      fun h => h.trans (d.prod_kpBlockScalar_shape π hπ a).symm⟩

/-- An enumeration is compatible with the central character of a metaplectic tensor product,
on the segment shape, of irreducible factors whose scalar power values are the segment scalar
products. -/
theorem KPMultisegmentOrdering.isCompatible_of_coarse_tensor
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (π : ∀ i : Fin d.shape.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hirr : ∀ i, letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible)
    (hπ : ∀ i a, kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.shape.leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε d.shape)
    (hτ : IsGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
      (fun i => K (d.shape.size i)) H c mτ hA (fun i => D (d.shape.size i)) hd π ω τ) :
    d.IsCompatible ω := by
  have ht := (isGenuineMetaplecticTensorProduct_iff_of_comparison d.shape n (G r) hn (D r) ε
    (fun i => K (d.shape.size i)) H c mτ m hA (fun i => D (d.shape.size i)) hd π ω τ).mp hτ
  exact (d.coarse_compatible_iff_isCompatible hd m hm m₀ hm₀ hskew hrad htorus π hirr hπ ω).mp
    (centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct d.shape n (G r) hn (D r) ε
      (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) hd π hirr ω τ ht)

/-- In positive degree, an enumeration is compatible with the central character of any
realization of its ordered product of the representations `Z(Δᵢ)`, provided every block shape
of positive rank admits a comparison with identity cochain. -/
theorem KPMultisegmentOrdering.IsSocleProduct.isCompatible
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) (hr : 0 < r)
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hP : d.IsSocleProduct ω P) :
    d.IsCompatible ω := by
  rcases hP with ⟨hd, π, hπ, mτ, τ, hτ, -⟩ | ⟨h0, -⟩
  · have hirr (i : Fin d.shape.length) :
        letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible := by
      obtain ⟨ωᵢ, hᵢ⟩ := hπ i
      exact KPCuspidalSegment.socle_isIrreducible (d.segments i) ωᵢ (π i) hᵢ
    have hval (i : Fin d.shape.length) (a : Fˣ) :
        kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i) := by
      obtain ⟨ωᵢ, hᵢ⟩ := hπ i
      exact KPCuspidalSegment.kpScalarPowerValue_of_socle hcmp hskew hrad htorus
        (d.segments i) ωᵢ (π i) hᵢ a
    obtain ⟨m, hm⟩ := hcmp hr d.shape
    obtain ⟨m₀, hm₀⟩ := hcmp hr d.cuspidalShape
    exact d.isCompatible_of_coarse_tensor hd m hm m₀ hm₀ hskew hrad htorus π hirr hval ω mτ τ hτ
  · have hsum : ∑ i, (d.segments i).val.degree = 0 :=
      Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
    exact (hr.ne' (d.degree_sum.symm.trans hsum)).elim

/-- In positive degree, an enumeration is compatible with the central character of any
realization of its ordered product of the representations `L(Δᵢ)`, provided every block shape
of positive rank admits a comparison with identity cochain. -/
theorem KPMultisegmentOrdering.IsCosocleProduct.isCompatible
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) (hr : 0 < r)
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {Q : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hQ : d.IsCosocleProduct ω Q) :
    d.IsCompatible ω := by
  rcases hQ with ⟨hd, π, hπ, mτ, τ, hτ, -⟩ | ⟨h0, -⟩
  · have hirr (i : Fin d.shape.length) :
        letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible := by
      obtain ⟨ωᵢ, hᵢ⟩ := hπ i
      exact KPCuspidalSegment.head_isIrreducible (d.segments i) ωᵢ (π i) hᵢ
    have hval (i : Fin d.shape.length) (a : Fˣ) :
        kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i) := by
      obtain ⟨ωᵢ, hᵢ⟩ := hπ i
      exact KPCuspidalSegment.kpScalarPowerValue_of_head hcmp hskew hrad htorus
        (d.segments i) ωᵢ (π i) hᵢ a
    obtain ⟨m, hm⟩ := hcmp hr d.shape
    obtain ⟨m₀, hm₀⟩ := hcmp hr d.cuspidalShape
    exact d.isCompatible_of_coarse_tensor hd m hm m₀ hm₀ hskew hrad htorus π hirr hval ω mτ τ hτ
  · have hsum : ∑ i, (d.segments i).val.degree = 0 :=
      Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (h0 ▸ i.isLt)).elim
    exact (hr.ne' (d.degree_sum.symm.trans hsum)).elim

/-- Two characters compatible with the same nonempty enumeration differ by a determinant twist
of order dividing `n`. -/
theorem KPMultisegmentOrdering.exists_detTwist_of_isCompatible
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.cuspidalShape (fun i => K (d.cuspidalShape.size i)) H c)
      (G r) (MonoidHom.id (rootsOfUnity n F)) (d.cuspidalShape.leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {ω ω' : Subgroup.center (G r).Extension →* ℂˣ} (hω : d.IsCompatible ω)
    (hω' : d.IsCompatible ω') :
    ∃ χ : Fˣ →* ℂˣ, (∀ a, χ a ^ n = 1) ∧
      kpDeterminantTwistedCentralCharacter (K := K) (H := H) (c := c) (r := r) ω χ = ω' := by
  have hr := d.pos_of_length_pos hd
  obtain ⟨hε, hscalar⟩ := (d.isCompatible_iff_scalarProduct hd m₀ hm₀ hskew hrad htorus ω).mp hω
  obtain ⟨hε', hscalar'⟩ :=
    (d.isCompatible_iff_scalarProduct hd m₀ hm₀ hskew hrad htorus ω').mp hω'
  apply exists_kpDeterminantTwist_of_smallCenter_agreement (hn := hn) (hA := hA) (D := D)
    d.cuspidalShape hr (htorus r) hskew hrad ω ω'
  intro z hz
  obtain ⟨a, b, ha, hab⟩ := exists_scalar_power_of_mem_center_of_det n (G r) H c (htorus r) hr
    hskew hn hA hrad z.property
    (powerLeviPreimage_le_determinantPowerPreimage d.cuspidalShape n (G r) hz)
  let k := z.val.left
  let z₀ : Subgroup.center (G r).Extension := ⟨inl (G r) k, (G r).inl_mem_center k⟩
  let z₁ : Subgroup.center (G r).Extension :=
    ⟨scalarPowerLift (G r) n b, scalarPowerLift_mem_center (G r) n hA b⟩
  have hprod : z₀ * z₁ = z := Subtype.ext (by
    change inl (G r) k * scalarPowerLift (G r) n b = z.val
    rw [scalarPowerLift, hab, ← ha]
    exact inl_mul_sectionMap (G r) z.val)
  have hs : ω z₁ = ω' z₁ := Units.ext ((hscalar b).trans (hscalar' b).symm)
  rw [← hprod, map_mul, map_mul, show ω z₀ = ε.val k from hε k,
    show ω' z₀ = ε.val k from hε' k, hs]

end Langlands.KazhdanPatterson
