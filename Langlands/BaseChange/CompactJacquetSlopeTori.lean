import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.CompactJacquetSlopeWeylFibers

/-! # Torus representatives for an ordered slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open private glCentralizer_map_conj from Langlands.BaseChange.OrdinaryWeylOrbit

open GeneralLinear Jacquet JacquetLanglands QuotientIntegration Set _root_.Topology

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Rational maximal tori in the Levi with nonempty regular chamber. -/
abbrev CompactJacquetSlopeTorus (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) :=
  {T : WeylTorus F n // ∃ hT : T.val ≤ B.leviSubgroup F,
    (T.compactJacquetSlopePoints B hT).Nonempty}

namespace CompactJacquetSlopeTorus

variable {B : BlockShape n}

theorem le_levi (T : CompactJacquetSlopeTorus F B) : T.val.val ≤ B.leviSubgroup F :=
  T.property.choose

theorem nonempty_points (T : CompactJacquetSlopeTorus F B) :
    (T.val.compactJacquetSlopePoints B T.le_levi).Nonempty :=
  T.property.choose_spec

/-- Conjugacy of the tori by elements of the block Levi. -/
def IsLeviConjugate (T U : CompactJacquetSlopeTorus F B) : Prop :=
  ∃ x : B.leviSubgroup F, T.val.val.map (MulAut.conj x.val).toMonoidHom = U.val.val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjHom_comp (x y : GeneralLinear n F) :
    (MulAut.conj y).toMonoidHom.comp (MulAut.conj x).toMonoidHom =
      (MulAut.conj (y * x)).toMonoidHom := by
  ext z
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply, mul_inv_rev, mul_assoc]

theorem isLeviConjugate_equivalence :
    Equivalence (IsLeviConjugate (F := F) (B := B)) := by
  refine ⟨fun T => ⟨1, ?_⟩, ?_, ?_⟩
  · change T.val.val.map (MulAut.conj (1 : GeneralLinear n F)).toMonoidHom = T.val.val
    ext z
    simp [Subgroup.mem_map]
  · rintro T U ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    change U.val.val.map (MulAut.conj x.val⁻¹).toMonoidHom = T.val.val
    rw [← hx, Subgroup.map_map, conjHom_comp, inv_mul_cancel]
    ext z
    simp [Subgroup.mem_map]
  · rintro T U V ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨y * x, ?_⟩
    change T.val.val.map (MulAut.conj (y.val * x.val)).toMonoidHom = V.val.val
    rw [← conjHom_comp, ← Subgroup.map_map, hx, hy]

/-- One representative in each Levi conjugacy class of tori with a chamber. -/
def IsRepresentativeSet (S : Set (CompactJacquetSlopeTorus F B)) : Prop :=
  ∀ T : CompactJacquetSlopeTorus F B, ∃! U, U ∈ S ∧ T.IsLeviConjugate U

theorem exists_representativeSet : ∃ S : Set (CompactJacquetSlopeTorus F B),
    IsRepresentativeSet S := by
  let s : Setoid (CompactJacquetSlopeTorus F B) := ⟨_, isLeviConjugate_equivalence⟩
  refine ⟨range (fun c : Quotient s => c.out), fun T => ?_⟩
  refine ⟨(Quotient.mk s T).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · exact Setoid.symm (Quotient.mk_out (s := s) T)
  · rintro U ⟨⟨c, rfl⟩, hU⟩
    have hc : c = Quotient.mk s T := by
      rw [← Quotient.out_eq c]
      exact Quotient.sound (Setoid.symm hU)
    rw [hc]

/-- The image in the ambient group of the ordinary Weyl map on the torus chamber. -/
def orbitRange (T : CompactJacquetSlopeTorus F B) : Set (GeneralLinear n F) :=
  range (T.val.compactJacquetSlopeOrbitMap B T.le_levi)

theorem orbitRange_nonempty (T : CompactJacquetSlopeTorus F B) : T.orbitRange.Nonempty := by
  obtain ⟨t, ht⟩ := T.nonempty_points
  exact ⟨_, ⟨(leftQuotientMap T.val.val 1, ⟨t, ht⟩), rfl⟩⟩

theorem isOpen_orbitRange (T : CompactJacquetSlopeTorus F B) : IsOpen T.orbitRange := by
  let C := T.val.compactJacquetSlopePoints B T.le_levi
  have hr : T.orbitRange = T.val.ordinaryOrbitMap '' (univ ×ˢ C) := by
    ext g
    constructor
    · rintro ⟨⟨q, t⟩, rfl⟩
      exact ⟨(q, t.val), ⟨mem_univ _, t.property⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨(q, ⟨t, ht.2⟩), rfl⟩
  rw [hr]
  exact T.val.isOpenMap_ordinaryOrbitMap _
    (isOpen_univ.prod (T.val.isOpen_compactJacquetSlopePoints B T.le_levi))

theorem orbitRange_subset_saturation (T : CompactJacquetSlopeTorus F B) :
    T.orbitRange ⊆ compactJacquetSlopeSaturation B := by
  rintro g ⟨⟨q, t⟩, rfl⟩
  obtain ⟨m, hm, he⟩ :=
    (T.val.mem_compactJacquetSlopePoints_iff B T.le_levi t.val).mp t.property
  obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap T.val.val x = q := ⟨q.out, Quotient.out_eq q⟩
  exact ⟨m, x, hm, he ▸ t.val.property, by
    rw [WeylTorus.compactJacquetSlopeOrbitMap, WeylTorus.ordinaryOrbitMap_mk, he]⟩

theorem isLeviConjugate_of_mem_orbitRange {T U : CompactJacquetSlopeTorus F B}
    {g : GeneralLinear n F} (hT : g ∈ T.orbitRange) (hU : g ∈ U.orbitRange) :
    T.IsLeviConjugate U := by
  obtain ⟨⟨q, t⟩, ht⟩ := hT
  obtain ⟨⟨r, s⟩, hs⟩ := hU
  obtain ⟨p, rfl⟩ : ∃ p, leftQuotientMap T.val.val p = q := ⟨q.out, Quotient.out_eq q⟩
  obtain ⟨p', rfl⟩ : ∃ p', leftQuotientMap U.val.val p' = r := ⟨r.out, Quotient.out_eq r⟩
  obtain ⟨m, hm, hmt⟩ :=
    (T.val.mem_compactJacquetSlopePoints_iff B T.le_levi t.val).mp t.property
  obtain ⟨m', hm', hms⟩ :=
    (U.val.mem_compactJacquetSlopePoints_iff B U.le_levi s.val).mp s.property
  change p⁻¹ * t.val.val.val * p = g at ht
  change p'⁻¹ * s.val.val.val * p' = g at hs
  let x := p' * p⁻¹
  have he : x * t.val.val.val * x⁻¹ = s.val.val.val := by
    calc
      _ = p' * (p⁻¹ * t.val.val.val * p) * p'⁻¹ := by dsimp [x]; group
      _ = s.val.val.val := by rw [ht, ← hs]; group
  have hxinv : x⁻¹ ∈ B.leviSubgroup F :=
    (compactJacquetSlopeConjugacy F B B m m' x⁻¹ (hmt ▸ t.val.property) hm hm' (by
      rw [inv_inv, hmt, hms, he])).2
  refine ⟨⟨x, by simpa only [inv_inv] using (B.leviSubgroup F).inv_mem hxinv⟩, ?_⟩
  change T.val.val.map (MulAut.conj x).toMonoidHom = U.val.val
  rw [← T.val.glCentralizer_eq_of_regularPoint t.val, glCentralizer_map_conj, he,
    U.val.glCentralizer_eq_of_regularPoint s.val]

theorem iUnion_orbitRange_eq_saturation {S : Set (CompactJacquetSlopeTorus F B)}
    (hS : IsRepresentativeSet S) :
    ⋃ T : S, T.val.orbitRange = compactJacquetSlopeSaturation B := by
  refine le_antisymm (iUnion_subset fun T => T.val.orbitRange_subset_saturation) ?_
  rintro g ⟨m, p, hm, hreg, rfl⟩
  let a := B.leviEmbedding F m
  let T₀ : WeylTorus F n := ⟨glCentralizer a, a, hreg, rfl⟩
  have ha : a ∈ T₀.val := by
    change a ∈ glCentralizer a
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  let t₀ : T₀.regularPoints := ⟨⟨a, ha⟩, hreg⟩
  have hT₀ : T₀.val ≤ B.leviSubgroup F := by
    intro x hx
    change x ∈ glCentralizer a at hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    exact mem_leviSubgroup_of_commute_regular B hreg hx
  let T : CompactJacquetSlopeTorus F B := ⟨T₀, hT₀, t₀,
    (T₀.mem_compactJacquetSlopePoints_iff B hT₀ t₀).mpr ⟨m, hm, rfl⟩⟩
  obtain ⟨U, ⟨hU, x, hx⟩, _⟩ := hS T
  let y := (B.leviEquivContinuous F).symm x
  have hy : B.leviEmbedding F y = x.val :=
    congrArg Subtype.val ((B.leviEquivContinuous F).apply_symm_apply x)
  let b := x.val * a * x.val⁻¹
  have hb : b ∈ U.val.val := by
    rw [← hx]
    exact ⟨a, ha, rfl⟩
  have hbreg : IsRegularSemisimple b := by
    simpa only [b, inv_inv] using (isRegularSemisimple_conj_iff x.val⁻¹ a).mpr hreg
  let t : U.val.regularPoints := ⟨⟨b, hb⟩, hbreg⟩
  have ht : t ∈ U.val.compactJacquetSlopePoints B U.le_levi := by
    apply (U.val.mem_compactJacquetSlopePoints_iff B U.le_levi t).mpr
    refine ⟨y * m * y⁻¹, ?_, ?_⟩
    · simpa only [inv_inv] using (mem_compactJacquetSlopeChamber_conj_iff B y⁻¹ m).mpr hm
    · change B.leviEmbedding F (y * m * y⁻¹) = b
      rw [map_mul, map_mul, map_inv, hy]
  refine mem_iUnion.mpr ⟨⟨U, hU⟩, ⟨(leftQuotientMap U.val.val (x.val * p), ⟨t, ht⟩), ?_⟩⟩
  change (x.val * p)⁻¹ * b * (x.val * p) = p⁻¹ * a * p
  dsimp only [b]
  group

theorem pairwiseDisjoint_orbitRange {S : Set (CompactJacquetSlopeTorus F B)}
    (hS : IsRepresentativeSet S) :
    Pairwise fun T U : S => Disjoint T.val.orbitRange U.val.orbitRange := by
  intro T U hne
  refine disjoint_left.mpr fun {g} ht hu => hne (Subtype.ext ?_)
  obtain ⟨_, _, huniq⟩ := hS T.val
  exact (huniq T.val ⟨T.property, isLeviConjugate_equivalence.refl T.val⟩).trans
    (huniq U.val ⟨U.property, isLeviConjugate_of_mem_orbitRange ht hu⟩).symm

theorem countable_representativeSet {S : Set (CompactJacquetSlopeTorus F B)}
    (hS : IsRepresentativeSet S) : S.Countable := by
  let := LocalFieldTopology.generalLinear_secondCountableTopology F n
  exact (pairwiseDisjoint_orbitRange hS).countable_of_isOpen_disjoint
    (fun T => T.val.isOpen_orbitRange) (fun T => T.val.orbitRange_nonempty)

end CompactJacquetSlopeTorus

/-- A set of Levi torus representatives gives a countable open partition
of a regular slope saturation. -/
def CompactJacquetSlopeToriStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n),
    (∃ S : Set (CompactJacquetSlopeTorus F B), CompactJacquetSlopeTorus.IsRepresentativeSet S) ∧
      ∀ S : Set (CompactJacquetSlopeTorus F B), CompactJacquetSlopeTorus.IsRepresentativeSet S →
        S.Countable ∧ (∀ T : S, IsOpen T.val.orbitRange ∧ T.val.orbitRange.Nonempty) ∧
          Pairwise (fun T U : S => Disjoint T.val.orbitRange U.val.orbitRange) ∧
            ⋃ T : S, T.val.orbitRange = compactJacquetSlopeSaturation B

theorem compactJacquetSlopeTori : CompactJacquetSlopeToriStatement.{u} := by
  intro F _ _ _ _ n B
  open CompactJacquetSlopeTorus in
  exact ⟨exists_representativeSet, fun S hS =>
    ⟨countable_representativeSet hS, fun T => ⟨T.val.isOpen_orbitRange, T.val.orbitRange_nonempty⟩,
      pairwiseDisjoint_orbitRange hS, iUnion_orbitRange_eq_saturation hS⟩⟩

end Langlands.BaseChange
