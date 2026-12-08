import Langlands.BaseChange.BlockWeylOrbitMeasure
import Langlands.BaseChange.CompactJacquetLeviTorusProduct
import Langlands.BaseChange.CompactJacquetSlopeTori

/-! # Product Weyl coordinates in a regular Levi slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands QuotientIntegration Set

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n}

/-- The elements of the ordered Levi slope chamber that are regular in the ambient group. -/
def compactJacquetRegularLeviChamber (B : BlockShape n) : Set (B.Levi F) :=
  compactJacquetSlopeChamber B ∩
    (B.leviEmbedding F) ⁻¹' {g | IsRegularSemisimple g}

namespace CompactJacquetSlopeTorus

/-- The part of an ambient torus orbit range lying in the Levi slope chamber. -/
def leviOrbitRange (T : CompactJacquetSlopeTorus F B) : Set (B.Levi F) :=
  compactJacquetSlopeChamber B ∩ (B.leviEmbedding F) ⁻¹' T.orbitRange

theorem isOpen_leviOrbitRange (T : CompactJacquetSlopeTorus F B) :
    IsOpen T.leviOrbitRange :=
  (isOpen_compactJacquetSlopeChamber B).inter
    (T.isOpen_orbitRange.preimage (B.leviEmbeddingContinuous F).continuous)

theorem leviOrbitRange_subset_regularLeviChamber (T : CompactJacquetSlopeTorus F B) :
    T.leviOrbitRange ⊆ compactJacquetRegularLeviChamber B := by
  intro m hm
  obtain ⟨⟨q, t⟩, ht⟩ := hm.2
  refine ⟨hm.1, ?_⟩
  change IsRegularSemisimple (B.leviEmbedding F m)
  rw [← ht]
  exact T.val.isRegularSemisimple_ordinaryOrbitMap (q, t.val)

theorem iUnion_leviOrbitRange_eq_regularLeviChamber
    {S : Set (CompactJacquetSlopeTorus F B)} (hS : IsRepresentativeSet S) :
    (⋃ T : S, T.val.leviOrbitRange) = compactJacquetRegularLeviChamber B := by
  refine le_antisymm (iUnion_subset fun T => T.val.leviOrbitRange_subset_regularLeviChamber) ?_
  intro m hm
  have hg : B.leviEmbedding F m ∈ compactJacquetSlopeSaturation B :=
    ⟨m, 1, hm.1, hm.2, by simp⟩
  rw [← iUnion_orbitRange_eq_saturation hS] at hg
  obtain ⟨T, ht⟩ := mem_iUnion.mp hg
  exact mem_iUnion.mpr ⟨T, hm.1, ht⟩

theorem pairwiseDisjoint_leviOrbitRange {S : Set (CompactJacquetSlopeTorus F B)}
    (hS : IsRepresentativeSet S) :
    Pairwise fun T U : S => Disjoint T.val.leviOrbitRange U.val.leviOrbitRange := by
  intro T U hne
  exact disjoint_left.mpr fun _ ht hu =>
    disjoint_left.mp (pairwiseDisjoint_orbitRange hS hne) ht.2 hu.2

theorem exists_regularLeviChamber_centralizer (T : CompactJacquetSlopeTorus F B) :
    ∃ a ∈ compactJacquetRegularLeviChamber B, glCentralizer (B.leviEmbedding F a) = T.val.val := by
  obtain ⟨t, ht⟩ := T.nonempty_points
  obtain ⟨a, ha, he⟩ := (T.val.mem_compactJacquetSlopePoints_iff B T.le_levi t).mp ht
  have hr : IsRegularSemisimple (B.leviEmbedding F a) := he ▸ t.property
  exact ⟨a, ⟨ha, hr⟩, he ▸ T.val.glCentralizer_eq_of_regularPoint t⟩

variable (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
  (ha : IsRegularSemisimple (B.leviEmbedding F a))
  (hT : glCentralizer (B.leviEmbedding F a) = T.val.val)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockWeylOrbitMap_eq_conj
    (x : ∀ i, LeftQuotient (blockCentralizerTorus B a ha i).val ×
      (blockCentralizerTorus B a ha i).regularPoints) :
    ∃ p : B.Levi F, blockWeylOrbitMap (blockCentralizerTorus B a ha) x =
      p⁻¹ * (fun i => (x i).2.val.val) * p := by
  refine ⟨fun i => (x i).1.out, funext fun i => ?_⟩
  have hq : leftQuotientMap (blockCentralizerTorus B a ha i).val (x i).1.out = (x i).1 :=
    Quotient.out_eq (x i).1
  change (blockCentralizerTorus B a ha i).ordinaryOrbitMap ((x i).1, (x i).2) =
    ((x i).1.out)⁻¹ * (x i).2.val.val * (x i).1.out
  rw [← (blockCentralizerTorus B a ha i).ordinaryOrbitMap_mk, hq]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blockWeylOrbitMap_mem_regularLeviChamber_iff
    (x : ∀ i, LeftQuotient (blockCentralizerTorus B a ha i).val ×
      (blockCentralizerTorus B a ha i).regularPoints) :
    blockWeylOrbitMap (blockCentralizerTorus B a ha) x ∈ compactJacquetRegularLeviChamber B ↔
      (fun i => (x i).2.val.val) ∈ compactJacquetRegularLeviChamber B := by
  obtain ⟨p, hp⟩ := blockWeylOrbitMap_eq_conj a ha x
  rw [hp]
  change (_ ∈ compactJacquetSlopeChamber B ∧ IsRegularSemisimple (B.leviEmbedding F _)) ↔
    (_ ∈ compactJacquetSlopeChamber B ∧ IsRegularSemisimple (B.leviEmbedding F _))
  rw [mem_compactJacquetSlopeChamber_conj_iff, map_mul, map_mul, map_inv,
    isRegularSemisimple_conj_iff]

include hT

/-- In the product Weyl coordinates, the Levi orbit region restricts only the torus variable. -/
theorem blockWeylOrbitMap_mem_leviOrbitRange_iff
    (x : ∀ i, LeftQuotient (blockCentralizerTorus B a ha i).val ×
      (blockCentralizerTorus B a ha i).regularPoints) :
    blockWeylOrbitMap (blockCentralizerTorus B a ha) x ∈ T.leviOrbitRange ↔
      (fun i => (x i).2.val.val) ∈ compactJacquetRegularLeviChamber B := by
  refine ⟨fun hx => (blockWeylOrbitMap_mem_regularLeviChamber_iff a ha x).mp
    (T.leviOrbitRange_subset_regularLeviChamber hx), ?_⟩
  intro hb
  let b : B.Levi F := fun i => (x i).2.val.val
  have hmem : B.leviEmbedding F b ∈ T.val.val :=
    (T.val.leviEmbedding_mem_iff B a ha hT b).mpr fun i => (x i).2.val.property
  let t : T.val.regularPoints := ⟨⟨B.leviEmbedding F b, hmem⟩, hb.2⟩
  have ht : t ∈ T.val.compactJacquetSlopePoints B T.le_levi :=
    (T.val.mem_compactJacquetSlopePoints_iff B T.le_levi t).mpr ⟨b, hb.1, rfl⟩
  obtain ⟨p, hp⟩ := blockWeylOrbitMap_eq_conj a ha x
  refine ⟨((blockWeylOrbitMap_mem_regularLeviChamber_iff a ha x).mpr hb).1,
    ⟨(leftQuotientMap T.val.val (B.leviEmbedding F p), ⟨t, ht⟩), ?_⟩⟩
  change (B.leviEmbedding F p)⁻¹ * B.leviEmbedding F b * B.leviEmbedding F p =
    B.leviEmbedding F (blockWeylOrbitMap (blockCentralizerTorus B a ha) x)
  rw [hp, map_mul, map_mul, map_inv]

/-- Restricting the image of the product Weyl map to the regular slope chamber gives the
Levi region of the ambient torus. -/
theorem regularLeviChamber_inter_range_blockWeylOrbitMap :
    compactJacquetRegularLeviChamber B ∩ range (blockWeylOrbitMap (blockCentralizerTorus B a ha)) =
      T.leviOrbitRange := by
  apply le_antisymm
  · rintro _ ⟨hm, x, rfl⟩
    exact (T.blockWeylOrbitMap_mem_leviOrbitRange_iff a ha hT x).mpr
      ((blockWeylOrbitMap_mem_regularLeviChamber_iff a ha x).mp hm)
  · intro m hm
    refine ⟨T.leviOrbitRange_subset_regularLeviChamber hm, ?_⟩
    obtain ⟨⟨q, t⟩, horbit⟩ := hm.2
    obtain ⟨p, rfl⟩ : ∃ p, leftQuotientMap T.val.val p = q := ⟨q.out, Quotient.out_eq q⟩
    obtain ⟨b, hb, hbt⟩ :=
      (T.val.mem_compactJacquetSlopePoints_iff B T.le_levi t.val).mp t.property
    have hreg : IsRegularSemisimple (B.leviEmbedding F b) := hbt ▸ t.val.property
    have hp : p⁻¹ * B.leviEmbedding F b * p = B.leviEmbedding F m := by
      simpa only [WeylTorus.compactJacquetSlopeOrbitMap, WeylTorus.ordinaryOrbitMap_mk, hbt]
        using horbit
    obtain ⟨y, rfl⟩ := (compactJacquetSlopeConjugacy F B B b m p hreg hb hm.1 hp).2
    have hy : y⁻¹ * b * y = m := (B.leviEmbedding_injective F) (by
      simpa only [map_mul, map_inv] using hp)
    have hmem := (T.val.leviEmbedding_mem_iff B a ha hT b).mp (hbt ▸ t.val.val.property)
    refine ⟨fun i => (leftQuotientMap (blockCentralizerTorus B a ha i).val (y i),
      ⟨⟨b i, hmem i⟩, isRegularSemisimple_block B hreg i⟩), funext fun i => ?_⟩
    exact congrFun hy i

end CompactJacquetSlopeTorus

theorem isOpen_compactJacquetRegularLeviChamber (B : BlockShape n) :
    IsOpen (compactJacquetRegularLeviChamber (F := F) B) := by
  obtain ⟨S, hS⟩ := CompactJacquetSlopeTorus.exists_representativeSet (F := F) (B := B)
  rw [← CompactJacquetSlopeTorus.iUnion_leviOrbitRange_eq_regularLeviChamber hS]
  exact isOpen_iUnion fun T => T.val.isOpen_leviOrbitRange

/-- The regular Levi chamber is partitioned by torus regions, each of which is the
chamber part of a product Weyl image with a restriction in the torus coordinates. -/
def CompactJacquetLeviSlopeChartStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n),
    (∀ S : Set (CompactJacquetSlopeTorus F B), CompactJacquetSlopeTorus.IsRepresentativeSet S →
      (⋃ T : S, T.val.leviOrbitRange) = compactJacquetRegularLeviChamber B ∧
        Pairwise fun T U : S => Disjoint T.val.leviOrbitRange U.val.leviOrbitRange) ∧
    ∀ T : CompactJacquetSlopeTorus F B, IsOpen T.leviOrbitRange ∧
      (∃ a ∈ compactJacquetRegularLeviChamber B, glCentralizer (B.leviEmbedding F a) = T.val.val) ∧
      ∀ (a : B.Levi F) (ha : IsRegularSemisimple (B.leviEmbedding F a)),
        glCentralizer (B.leviEmbedding F a) = T.val.val →
        compactJacquetRegularLeviChamber B ∩
            range (blockWeylOrbitMap (blockCentralizerTorus B a ha)) = T.leviOrbitRange ∧
        (blockWeylOrbitMap (blockCentralizerTorus B a ha)) ⁻¹' T.leviOrbitRange =
          {x | (fun i => (x i).2.val.val) ∈ compactJacquetRegularLeviChamber B}

theorem compactJacquetLeviSlopeChart : CompactJacquetLeviSlopeChartStatement.{u} := by
  intro F _ _ _ _ n B
  refine ⟨fun S hS => ⟨CompactJacquetSlopeTorus.iUnion_leviOrbitRange_eq_regularLeviChamber hS,
    CompactJacquetSlopeTorus.pairwiseDisjoint_leviOrbitRange hS⟩, fun T => ?_⟩
  refine ⟨T.isOpen_leviOrbitRange, T.exists_regularLeviChamber_centralizer, fun a ha hT =>
    ⟨T.regularLeviChamber_inter_range_blockWeylOrbitMap a ha hT, Set.ext fun x => ?_⟩⟩
  exact T.blockWeylOrbitMap_mem_leviOrbitRange_iff a ha hT x

end Langlands.BaseChange
