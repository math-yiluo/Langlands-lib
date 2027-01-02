import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.Aubert.General.RationalCellWeights
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupTheory.SubgroupConjugation

/-! # Simultaneous Haar corrections for standard Levi subgroups

Compare a cell level with its intersection with any second cell level.
Normalize the resulting Levi volumes by summing over a finite Weyl group.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical ENNReal
universe u

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

namespace CellWeights

section Index

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable [T2Space H] [SecondCountableTopology H]

/-- Under multiplication the preimage of `L` is a rectangle. Compare its
measure with that of the whole product, using the same Haar scalar for both. -/
private theorem index_product [CompactSpace H] (A B L : Subgroup H)
    (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H)) (hL : IsOpen (L : Set H))
    (h : ∀ x : H, ∃ a ∈ A, ∃ b ∈ B, x = a * b)
    (hs : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ L → a ∈ L ∧ b ∈ L) :
    L.index = L.relIndex A * L.relIndex B := by
  borelize H
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  have : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (A : Set H))
  have : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology (B : Set H))
  let μ : Measure H := Measure.haar
  let α : Measure A := Measure.haar
  let β : Measure B := Measure.haar
  let f : A × B → H := fun t => t.1.val * t.2.val
  have hf : Measurable f :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  obtain ⟨c, _, hc⟩ := CompactFactorization.exists_pos_eq_smul_map_mul_prod μ A hA B
    hB.isCompact h α β
  have hpre : f ⁻¹' (L : Set H) = (L.subgroupOf A : Set A) ×ˢ (L.subgroupOf B : Set B) := by
    ext ⟨a, b⟩
    exact ⟨hs _ a.property _ b.property, fun h => L.mul_mem h.1 h.2⟩
  have hu : μ Set.univ = (c : ℝ≥0∞) * (α Set.univ * β Set.univ) := by
    rw [hc, Measure.smul_apply, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod]
    rfl
  have hl : μ L = (c : ℝ≥0∞) * (α (L.subgroupOf A) * β (L.subgroupOf B)) := by
    rw [hc, Measure.smul_apply, Measure.map_apply hf hL.measurableSet, hpre, Measure.prod_prod]
    rfl
  have : Finite (H ⧸ L) := L.quotient_finite_of_isOpen hL
  have : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (L.subgroupOf A).FiniteIndex :=
    Haar.finiteIndex_subgroupOf_compact_open A L hA.isCompact hL
  have : (L.subgroupOf B).FiniteIndex :=
    Haar.finiteIndex_subgroupOf_compact_open B L hB.isCompact hL
  have hα := (L.subgroupOf A).index_mul_measure
    (hL.preimage continuous_subtype_val).measurableSet α
  have hβ := (L.subgroupOf B).index_mul_measure
    (hL.preimage continuous_subtype_val).measurableSet β
  have he : (L.index : ℝ≥0∞) = ↑(L.relIndex A * L.relIndex B) := by
    apply (ENNReal.mul_left_inj (hL.measure_ne_zero μ ⟨1, L.one_mem⟩)
      (measure_ne_top μ (L : Set H))).mp
    rw [L.index_mul_measure hL.measurableSet μ, hu, hl, ← hα, ← hβ,
      Nat.cast_mul, Subgroup.relIndex, Subgroup.relIndex]
    ac_rfl
  exact_mod_cast he

end Index

variable {H : Type u} [Group H]

private def Factors (K A B : Subgroup H) : Prop :=
  ∀ x ∈ K, ∃ a ∈ A ⊓ K, ∃ b ∈ B ⊓ K, x = a * b

private theorem split_of_factors {K A B : Subgroup H} (hf : Factors K A B)
    (hd : ∀ x ∈ A, x ∈ B → x = 1) (a : H) (ha : a ∈ A) (b : H) (hb : b ∈ B)
    (hab : a * b ∈ K) : a ∈ K ∧ b ∈ K := by
  obtain ⟨a', ha', b', hb', he⟩ := hf _ hab
  have heq : a'⁻¹ * a = b' * b⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
      _ = b' * b⁻¹ := by rw [he]; group
  have haa : a' = a := inv_mul_eq_one.mp (hd _ (A.mul_mem (A.inv_mem ha'.1) ha)
    (heq.symm ▸ B.mul_mem hb'.1 (B.inv_mem hb)))
  subst a'
  exact ⟨ha'.2, (mul_left_cancel he).symm ▸ hb'.2⟩

variable [TopologicalSpace H] [IsTopologicalGroup H]

private theorem relIndex_product [T2Space H] [SecondCountableTopology H]
    {K A B L : Subgroup H} (hK : IsCompact (K : Set H)) (hL : IsOpen (L : Set H))
    (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H))
    (h : Factors K A B) (hs : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ L → a ∈ L ∧ b ∈ L) :
    L.relIndex K = L.relIndex (A ⊓ K) * L.relIndex (B ⊓ K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set H))
  have e (D : Subgroup H) : (L.subgroupOf K).relIndex (D.subgroupOf K) =
      L.relIndex (D ⊓ K) := by
    rw [Subgroup.subgroupOf, Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype]
  rw [← e, ← e]
  apply index_product _ _ _ (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (hL.preimage continuous_subtype_val)
  · intro x
    obtain ⟨a, ha, b, hb, hx⟩ := h _ x.property
    exact ⟨⟨a, ha.2⟩, ha.1, ⟨b, hb.2⟩, hb.1, Subtype.ext hx⟩
  · exact fun a ha b hb => hs a.val ha b.val hb

section Three

variable {P M U O : Subgroup H}

omit [IsTopologicalGroup H] [TopologicalSpace H] in
private theorem factors_of_cell (d : IsSemidirectDecomposition P M U)
    (hd : ∀ x ∈ O, x ∈ P → x = 1) {K : Subgroup H}
    (h : HasIwahoriIntersectionDecomposition K M U O) :
    Factors K O P ∧ Factors (P ⊓ K) M U := by
  have hf (x : H) (hx : x ∈ K) :
      ∃ o ∈ O ⊓ K, ∃ m ∈ M ⊓ K, ∃ u ∈ U ⊓ K, x = o * (m * u) := by
    obtain ⟨⟨o, m, u⟩, he⟩ := h.2 ⟨x, hx⟩
    exact ⟨o, And.symm o.property, m, And.symm m.property, u, And.symm u.property,
      (congrArg Subtype.val he.symm).trans (mul_assoc _ _ _)⟩
  constructor
  · intro x hx
    obtain ⟨o, ho, m, hm, u, hu, he⟩ := hf x hx
    exact ⟨o, ho, m * u, ⟨P.mul_mem (d.levi_le hm.1) (d.unipotent_le hu.1),
      K.mul_mem hm.2 hu.2⟩, he⟩
  · intro x hx
    obtain ⟨o, ho, m, hm, u, hu, he⟩ := hf x hx.2
    have hoP : o ∈ P := by
      rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
      exact P.mul_mem hx.1 (P.inv_mem (P.mul_mem (d.levi_le hm.1) (d.unipotent_le hu.1)))
    rw [hd _ ho.1 hoP, one_mul] at he
    exact ⟨m, ⟨hm.1, d.levi_le hm.1, hm.2⟩, u, ⟨hu.1, d.unipotent_le hu.1, hu.2⟩, he⟩

/-- First separate the opposite radical from the parabolic, then split
the latter into Levi and radical. The levels can be incomparable. -/
private theorem relIndex_cell [T2Space H] [SecondCountableTopology H]
    (d : IsSemidirectDecomposition P M U) (hd : ∀ x ∈ O, x ∈ P → x = 1)
    (hP : IsClosed (P : Set H)) (hM : IsClosed (M : Set H))
    (hU : IsClosed (U : Set H)) (hO : IsClosed (O : Set H)) {K L : Subgroup H}
    (hK : IsCompact (K : Set H)) (hL : IsOpen (L : Set H))
    (hf : HasIwahoriIntersectionDecomposition K M U O)
    (hg : HasIwahoriIntersectionDecomposition L M U O) :
    L.relIndex K = L.relIndex (O ⊓ K) * (L.relIndex (M ⊓ K) * L.relIndex (U ⊓ K)) := by
  obtain ⟨f, f'⟩ := factors_of_cell d hd hf
  obtain ⟨g, g'⟩ := factors_of_cell d hd hg
  rw [relIndex_product hK hL hO hP f (split_of_factors g hd)]
  have hmu : ∀ x ∈ M, x ∈ U → x = 1 := by
    intro x hx hy
    have hp := d.projection_levi ⟨x, hx⟩
    exact congrArg Subtype.val (hp.symm.trans (d.projection_unipotent ⟨x, hy⟩))
  have hl : ∀ m ∈ M, ∀ u ∈ U, m * u ∈ L → m ∈ L ∧ u ∈ L := by
    intro m hm u hu hmuL
    have hs := split_of_factors g' hmu m hm u hu
      ⟨P.mul_mem (d.levi_le hm) (d.unipotent_le hu), hmuL⟩
    exact ⟨hs.1.2, hs.2.2⟩
  have hc : IsCompact (↑(P ⊓ K) : Set H) := hK.inter_left hP
  rw [relIndex_product hc hL hM hU f' hl, ← inf_assoc, inf_eq_left.mpr d.levi_le,
    ← inf_assoc, inf_eq_left.mpr d.unipotent_le]

end Three

section Volumes

private def vol [LocallyCompactSpace H] (K : Subgroup H) : ℝ :=
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  (Measure.haar (K : Set H)).toReal

private theorem vol_pos [LocallyCompactSpace H] {K : Subgroup H}
    (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H)) : 0 < vol K := by
  borelize H
  exact ENNReal.toReal_pos (ho.measure_ne_zero Measure.haar ⟨1, K.one_mem⟩) hc.measure_ne_top

private theorem vol_inter [LocallyCompactSpace H] {K L : Subgroup H}
    (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) (hl : IsOpen (L : Set H)) :
    vol K = L.relIndex K * vol (L ⊓ K) := by
  borelize H
  have e := Haar.relIndex_mul_measure Measure.haar K (L ⊓ K) hc ho (hl.inter ho) inf_le_right
  rw [Subgroup.inf_relIndex_right] at e
  have ht := congrArg ENNReal.toReal e.symm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at ht
  exact ht

/-- Haar volume of the trace of `K` in `M`, using the Haar measure of `M`. -/
private def mass (M : Subgroup H) [LocallyCompactSpace M] (K : Subgroup H) : ℝ :=
  vol (K.subgroupOf M)

private theorem mass_pos {M K : Subgroup H} [LocallyCompactSpace M]
    (hM : IsClosed (M : Set H)) (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H)) :
    0 < mass M K :=
  vol_pos (ho.preimage continuous_subtype_val)
    (hM.isClosedEmbedding_subtypeVal.isCompact_preimage hc)

private theorem mass_inter {M K L : Subgroup H} [LocallyCompactSpace M]
    (hM : IsClosed (M : Set H)) (hc : IsCompact (K : Set H))
    (ho : IsOpen (K : Set H)) (hl : IsOpen (L : Set H)) :
    mass M K = L.relIndex (M ⊓ K) * mass M (L ⊓ K) := by
  have he : (L.subgroupOf M).relIndex (K.subgroupOf M) = L.relIndex (M ⊓ K) := by
    rw [Subgroup.subgroupOf, Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [← he]
  exact vol_inter (K := K.subgroupOf M) (L := L.subgroupOf M)
    (hM.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
    (ho.preimage continuous_subtype_val) (hl.preimage continuous_subtype_val)

variable [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    {P M U O : Subgroup H} [LocallyCompactSpace M] [LocallyCompactSpace U]
    [LocallyCompactSpace O]

private theorem compare_cell (d : IsSemidirectDecomposition P M U)
    (hd : ∀ x ∈ O, x ∈ P → x = 1)
    (hP : IsClosed (P : Set H)) (hM : IsClosed (M : Set H))
    (hU : IsClosed (U : Set H)) (hO : IsClosed (O : Set H))
    {K L : OpenSubgroup H} (hK : IsCompact (K : Set H))
    (hf : HasIwahoriIntersectionDecomposition K.toSubgroup M U O)
    (hg : HasIwahoriIntersectionDecomposition L.toSubgroup M U O) :
    vol K.toSubgroup / (mass U K.toSubgroup * mass O K.toSubgroup * mass M K.toSubgroup) =
      vol (L.toSubgroup ⊓ K.toSubgroup) / (mass U (L.toSubgroup ⊓ K.toSubgroup) *
        mass O (L.toSubgroup ⊓ K.toSubgroup) * mass M (L.toSubgroup ⊓ K.toSubgroup)) := by
  have he := relIndex_cell d hd hP hM hU hO hK L.isOpen hf hg
  have hn : (L.toSubgroup.relIndex K.toSubgroup : ℝ) ≠ 0 := by
    have hfin := Haar.finiteIndex_subgroupOf_compact_open K.toSubgroup L.toSubgroup hK L.isOpen
    exact Nat.cast_ne_zero.mpr (Subgroup.index_ne_zero_of_finite)
  have hm : mass U K.toSubgroup * mass O K.toSubgroup * mass M K.toSubgroup =
      (L.toSubgroup.relIndex K.toSubgroup : ℝ) * (mass U (L.toSubgroup ⊓ K.toSubgroup) *
        mass O (L.toSubgroup ⊓ K.toSubgroup) * mass M (L.toSubgroup ⊓ K.toSubgroup)) := by
    rw [mass_inter hU hK K.isOpen L.isOpen, mass_inter hO hK K.isOpen L.isOpen,
      mass_inter hM hK K.isOpen L.isOpen, he, Nat.cast_mul, Nat.cast_mul]
    ac_rfl
  rw [hm, vol_inter hK K.isOpen L.isOpen, mul_div_mul_left _ _ hn]

end Volumes

section Transport
open Group.RelativeWeyl
local notation "conjSub" => Group.RelativeWeyl.conjugateSubgroup

private theorem conj_open (g : H) {K : Subgroup H} (h : IsOpen (K : Set H)) :
    IsOpen (conjSub g K : Set H) :=
  ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isOpenMap _ h

private theorem conj_compact (g : H) {K : Subgroup H} (h : IsCompact (K : Set H)) :
    IsCompact (conjSub g K : Set H) :=
  h.image ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).continuous

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem conj_eq {A B : Subgroup H} (g : H)
    (h : ∀ x, x ∈ A ↔ g * x * g⁻¹ ∈ B) : conjSub g A = B := by
  ext y
  obtain ⟨x, rfl⟩ := (MulAut.conj g).surjective y
  exact (Subgroup.mem_map_iff_mem (K := A) (x := x) (f := (MulAut.conj g : H →* H))
    (MulAut.conj g).injective).trans (h x)

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem index_transport {M N K L R S : Subgroup H} (g : H)
    (ha : conjSub g (M ⊓ K) = N ⊓ S)
    (hb : conjSub g (M ⊓ L) = N ⊓ R) :
    L.relIndex (M ⊓ K) = R.relIndex (N ⊓ S) := by
  have e (A B C : Subgroup H) : (A ⊓ B).relIndex (A ⊓ C) = B.relIndex (A ⊓ C) := by
    rw [← Subgroup.inf_relIndex_right (A ⊓ B), inf_right_comm,
      ← inf_assoc, inf_idem, Subgroup.inf_relIndex_left]
  rw [← e M, ← e N, ← ha, ← hb]
  exact (Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g : H →* H)) _ _
    (MulAut.conj g).injective).symm

variable {M N : Subgroup H} [LocallyCompactSpace M] [LocallyCompactSpace N]

/-- Conjugation preserves the relative indices of the two intersections
in either order, and hence the ratio of their volumes. -/
private theorem mass_transport (g : H) (hM : IsClosed (M : Set H)) (hN : IsClosed (N : Set H))
    (hm : ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ N) {K L R : Subgroup H}
    (hKo : IsOpen (K : Set H)) (hK : IsCompact (K : Set H))
    (hLo : IsOpen (L : Set H)) (hL : IsCompact (L : Set H))
    (hRo : IsOpen (R : Set H)) (hR : IsCompact (R : Set H))
    (hl : ∀ x ∈ M, x ∈ L ↔ g * x * g⁻¹ ∈ R) :
    mass M K * mass N R = mass N (conjSub g K) * mass M L := by
  have ha : conjSub g (M ⊓ K) = N ⊓ conjSub g K := by
    unfold Group.RelativeWeyl.conjugateSubgroup
    rw [Subgroup.map_inf _ _ (MulAut.conj g : H →* H) (MulAut.conj g).injective]
    exact congrArg (· ⊓ conjSub g K) (conj_eq g hm)
  have hb : conjSub g (M ⊓ L) = N ⊓ R := by
    apply conj_eq
    intro x
    exact ⟨fun h => ⟨(hm x).mp h.1, (hl x h.1).mp h.2⟩,
      fun h => ⟨(hm x).mpr h.1, (hl x ((hm x).mpr h.1)).mpr h.2⟩⟩
  have hSo := conj_open g hKo
  have hS := conj_compact g hK
  rw [mass_inter hM hK hKo hLo, mass_inter hN hR hRo hSo, mass_inter hN hS hSo hRo,
    mass_inter hM hL hLo hKo, index_transport g ha hb, index_transport g hb ha,
    inf_comm L K, inf_comm R (conjSub g K)]
  ac_rfl

private theorem mass_inner (hm : ∀ m : M, Measure.modularCharacter m = 1)
    {g : H} (hg : g ∈ M) {K : Subgroup H} (hK : IsOpen (K : Set H)) :
    mass M (conjSub g K) = mass M K := by
  let m : M := ⟨g, hg⟩
  have he : (conjSub g K).subgroupOf M = conjSub m (K.subgroupOf M) := by
    symm
    apply conj_eq
    intro x
    exact (Subgroup.mem_map_iff_mem (K := K) (x := x.val) (f := (MulAut.conj g : H →* H))
      (MulAut.conj g).injective).symm
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  unfold mass
  rw [he]
  exact congrArg ENNReal.toReal (Cohomology.haar_conjugateSubgroup_eq hm m
    (K.subgroupOf M) (hK.preimage continuous_subtype_val))

variable (T : Subgroup H)

private theorem mass_lift (hZ : Group.RelativeWeyl.centralizer T ≤ M)
    (hm : ∀ m : M, Measure.modularCharacter m = 1)
    {K : Subgroup H} (hK : IsOpen (K : Set H)) (n n' : normalizer T)
    (he : (QuotientGroup.mk n : Group.RelativeWeyl.Weyl T) = QuotientGroup.mk n') :
    mass M (conjSub n.val K) = mass M (conjSub n'.val K) := by
  have hz : n * n'⁻¹ ∈ denominator T := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (denominator T) (n * n'⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact he
  have hh := mass_inner hm (hZ (show n.val * n'.val⁻¹ ∈ Group.RelativeWeyl.centralizer T
    from hz)) (conj_open n'.val hK)
  rwa [← conjugateSubgroup_mul, inv_mul_cancel_right] at hh

variable [Fintype (Group.RelativeWeyl.Weyl T)]

/-- Total volume of the traces of the Weyl translates of one reference level.
`mass_lift` justifies using any representatives when `M` is unimodular and
contains the centralizer. -/
private def scale (M : Subgroup H) [LocallyCompactSpace M] (K : Subgroup H) : ℝ :=
  ∑ w : Group.RelativeWeyl.Weyl T, mass M (conjSub w.out.val K)

private theorem scale_pos {K : Subgroup H} (hM : IsClosed (M : Set H))
    (hKo : IsOpen (K : Set H)) (hK : IsCompact (K : Set H)) : 0 < scale T M K := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  exact fun w _ => mass_pos hM (conj_open w.out.val hKo) (conj_compact w.out.val hK)

private theorem scale_balance (n : normalizer T) (hM : IsClosed (M : Set H))
    (hN : IsClosed (N : Set H)) (hZ : Group.RelativeWeyl.centralizer T ≤ N)
    (hu : ∀ m : N, Measure.modularCharacter m = 1)
    (hm : ∀ x, x ∈ M ↔ n.val * x * n.val⁻¹ ∈ N) {K L R : Subgroup H}
    (hKo : IsOpen (K : Set H)) (hK : IsCompact (K : Set H))
    (hLo : IsOpen (L : Set H)) (hL : IsCompact (L : Set H))
    (hRo : IsOpen (R : Set H)) (hR : IsCompact (R : Set H))
    (hl : ∀ x ∈ M, x ∈ L ↔ n.val * x * n.val⁻¹ ∈ R) :
    scale T M K * mass N R = scale T N K * mass M L := by
  let q := QuotientGroup.mk' (denominator T)
  unfold scale
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft (q n)) _ _ ?_
  intro w
  have e : q (n * w.out) = q (q n * w).out := by
    rw [map_mul, show q w.out = w from Quotient.out_eq' w]
    exact (Quotient.out_eq' (q n * w)).symm
  rw [mass_transport n.val hM hN hm (conj_open w.out.val hKo) (conj_compact w.out.val hK)
    hLo hL hRo hR hl, ← conjugateSubgroup_mul]
  exact congrArg (· * mass M L) (mass_lift T hZ hu hKo (n * w.out) (q n * w).out e)

end Transport

section Coefficients

variable [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
    {P M U O : Subgroup H} [LocallyCompactSpace M] [LocallyCompactSpace U]
    [LocallyCompactSpace O]

/-- A single nonzero factor works for all levels with the indicated cell
decomposition. The comparison through the intersection uses only the two
original decompositions. -/
private theorem exists_coefficient (d : IsSemidirectDecomposition P M U)
    (hd : ∀ x ∈ O, x ∈ P → x = 1)
    (hP : IsClosed (P : Set H)) (hM : IsClosed (M : Set H))
    (hU : IsClosed (U : Set H)) (hO : IsClosed (O : Set H)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ K : OpenSubgroup H, IsCompact (K : Set H) →
      HasIwahoriIntersectionDecomposition K.toSubgroup M U O →
      ambientCellVolume K = c * ((mass U K.toSubgroup : ℂ) * mass O K.toSubgroup) *
        mass M K.toSubgroup := by
  by_cases ex : ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      HasIwahoriIntersectionDecomposition K.toSubgroup M U O
  · obtain ⟨L, hL, hl⟩ := ex
    have pos (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) :
        0 < mass U K.toSubgroup * mass O K.toSubgroup * mass M K.toSubgroup :=
      mul_pos (mul_pos (mass_pos hU K.isOpen hK) (mass_pos hO K.isOpen hK))
        (mass_pos hM K.isOpen hK)
    let c := vol L.toSubgroup / (mass U L.toSubgroup * mass O L.toSubgroup * mass M L.toSubgroup)
    have hc : 0 < c := div_pos (vol_pos L.isOpen hL) (pos L hL)
    refine ⟨c, Complex.ofReal_ne_zero.mpr hc.ne', ?_⟩
    intro K hK hk
    have he := compare_cell d hd hP hM hU hO hK hk hl
    rw [inf_comm, ← compare_cell d hd hP hM hU hO hL hl hk] at he
    have hev : vol K.toSubgroup = c * (mass U K.toSubgroup * mass O K.toSubgroup *
        mass M K.toSubgroup) := (div_eq_iff (pos K hK).ne').mp he
    change (vol K.toSubgroup : ℂ) = _
    rw [hev, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc (c : ℂ)]
  · exact ⟨1, one_ne_zero, fun K hK hk => (ex ⟨K, hK, hk⟩).elim⟩

end Coefficients

private theorem balance_of_volume {a b d e v w : ℂ} {s t l r : ℝ}
    (hv : v = a * d * l) (hw : w = b * e * r) (h : s * r = t * l) :
    a * s * d * w = b * t * e * v := by
  rw [hv, hw]
  calc
    _ = (a * d * (b * e)) * ((s : ℂ) * r) := by ac_rfl
    _ = (a * d * (b * e)) * ((t : ℂ) * l) := by rw [← Complex.ofReal_mul, h, Complex.ofReal_mul]
    _ = _ := by ac_rfl

open scoped CategoryTheory.MonObj
attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
set_option maxHeartbeats 1000000 in
private theorem rational_coefficient {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
    (I : Finset (SimpleRoot i ν)) [LocallyCompactSpace (levi i ν I)] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ L, IsCellWeightLevel hG i ν hi hν I L →
      ambientCellVolume L = c * cellVolumeProduct hG i ν hi hν I L *
        mass (levi i ν I) L.toSubgroup := by
  have : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : SecondCountableTopology (RationalPoint k G.X) :=
    reductiveRationalPoint_secondCountable k G hG
  let z := standardCocharacterForDuality i ν standardCocharacter hG hi hν I
  have hU := canonicalStandardUnipotent_isClosed hG i ν hi hν I
  have hO := isClosed_oppositeUnipotent_localField i z.val
  have : LocallyCompactSpace (unipotent i ν I) := hU.locallyCompactSpace
  have : LocallyCompactSpace (oppositeUnipotent i z.val) := hO.locallyCompactSpace
  have hd : ∀ x ∈ oppositeUnipotent i z.val, x ∈ parabolic i ν I → x = 1 := by
    intro x hx hp
    have hstd := (standardCocharacter k G hG T i hi ν hν (rootSet i ν I)
      (rootSet_subset i ν I)).2 z.val z.property
    change x ∈ (standardParabolic i ν (rootSet i ν I)).carrier (Over.mk (𝟙 _)) at hp
    rw [hstd.1] at hp
    exact Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
      (CommGroupScheme.groupHom z.val ≫ i) hx hp
  obtain ⟨c, hc, he⟩ := exists_coefficient
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν standardCocharacter hG hi hν I)
    hd (isClosed_standard_parabolic i ν standardCocharacter hG hi hν I)
    (canonicalStandardLevi_isClosed i ν I) hU hO
  exact ⟨c, hc, fun L hL => he L hL.1 hL.2⟩

end CellWeights

open CellWeights
open scoped CategoryTheory.MonObj
attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology

set_option maxHeartbeats 1000000 in
/-- The two cell volumes admit simultaneous corrections compatible with
all normalizer conjugations between the standard Levis. -/
theorem rationalCellWeights : RationalCellWeightsStatement.{u} := by
  intro k _ _ _ _ G hG _ T i ν hi hν _ _
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : Finite (Weyl i) := canonicalWeyl_finite hG i hi ν hν
  let : Fintype (Weyl i) := Fintype.ofFinite _
  have hM := canonicalStandardLevi_isClosed i ν
  have loc (I : Finset (SimpleRoot i ν)) : LocallyCompactSpace (levi i ν I) :=
    (hM I).locallyCompactSpace
  obtain ⟨K, hK⟩ := BruhatTits.rationalPoint_exists_compactOpenSubgroup k G
  choose c hc he using fun I => rational_coefficient hG i ν hi hν I
  refine ⟨fun I => c I * scale (torusPoints i) (levi i ν I) K.toSubgroup, ?_, ?_⟩
  · intro I
    exact mul_ne_zero (hc I) (Complex.ofReal_ne_zero.mpr
      (scale_pos (torusPoints i) (hM I) K.isOpen hK).ne')
  · intro I J n hn L R hL hR hl
    have hu := standardLevi_modularCharacter_eq_one i ν rationalReductiveUnimodularity
      dynamicCentralizerReductive standardCocharacter hG hi hν J
    have hz := pointCentralizer_le_levi i ν (canonicalPointCentralizerComparison hG i hi) J
    exact balance_of_volume (he I L hL) (he J R hR)
      (scale_balance (torusPoints i) n (hM I) (hM J) hz hu hn K.isOpen hK
        L.isOpen hL.1 R.isOpen hR.1 hl)

end Langlands.Aubert.General.RationalPointFamily
