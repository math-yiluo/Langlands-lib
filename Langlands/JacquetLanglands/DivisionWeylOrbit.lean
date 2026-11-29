import Langlands.Analysis.Local.QuotientMeasure
import Langlands.JacquetLanglands.MatchingWeylGroups
import Langlands.JacquetLanglands.RegularDivisionCentralizer

/-! # Weyl orbits for the unit group of a division algebra -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange Langlands.CentralSimple Langlands.QuotientIntegration
open Set _root_.Topology

universe u

/-- A maximal torus described by the centralizer of a regular division unit. -/
abbrev DivisionWeylTorus (F D : Type u) [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] :=
  {H : Subgroup Dˣ // ∃ γ, IsRegular F D γ ∧ divisionCentralizer γ = H}

namespace DivisionWeylTorus

variable {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- The regular elements of the torus. -/
def regularPoints (T : DivisionWeylTorus F D) : Set T.val := {t | IsRegular F D t.val}

/-- The rational normalizer of the torus modulo the torus. -/
abbrev RationalWeylGroup (T : DivisionWeylTorus F D) :=
  (Subgroup.normalizer (T.val : Set Dˣ)) ⧸ T.val.subgroupOf (Subgroup.normalizer (T.val : Set Dˣ))

/-- The rational points of a regular centralizer commute. -/
theorem val_mul_comm (T : DivisionWeylTorus F D) (a b : T.val) : a * b = b * a := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  have ha : a.val ∈ divisionCentralizer γ := hT.symm ▸ a.property
  have hb : b.val ∈ divisionCentralizer γ := hT.symm ▸ b.property
  exact Subtype.ext (congrArg (fun z : divisionCentralizer γ => z.val)
    (divisionCentralizer_mul_comm F D hγ ⟨a.val, ha⟩ ⟨b.val, hb⟩))

private theorem mem_centralizer_iff (x t : Dˣ) : x ∈ divisionCentralizer t ↔ Commute x t := by
  rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  rfl

private theorem centralizer_le_of_commute {a b : Dˣ}
    (ha : IsRegular F D a) (hab : Commute a b) :
    divisionCentralizer a ≤ divisionCentralizer b := by
  intro x hx
  apply (mem_centralizer_iff x b).mpr
  have hb := (mem_centralizer_iff b a).mpr hab.symm
  exact congrArg Subtype.val (divisionCentralizer_mul_comm F D ha ⟨x, hx⟩ ⟨b, hb⟩)

/-- Any regular point of a maximal torus has the torus as its full centralizer. -/
theorem centralizer_eq (T : DivisionWeylTorus F D) (t : T.regularPoints) :
    divisionCentralizer t.val.val = T.val := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  have ht : t.val.val ∈ divisionCentralizer γ := hT.symm ▸ t.val.property
  have h := (mem_centralizer_iff _ _).mp ht
  exact (le_antisymm (centralizer_le_of_commute t.property h)
    (centralizer_le_of_commute hγ h.symm)).trans hT

/-- The division Weyl map conjugates a regular torus point by a coset representative. -/
def orbitMap (T : DivisionWeylTorus F D) : LeftQuotient T.val × T.regularPoints → Dˣ :=
  fun (q, t) => descend T.val (fun x => x⁻¹ * t.val.val * x) (fun k x => by
    have h := congrArg (fun z : T.val => z.val) (T.val_mul_comm k t.val)
    change k.val * t.val.val = t.val.val * k.val at h
    calc
      (k.val * x)⁻¹ * t.val.val * (k.val * x) =
          x⁻¹ * (k.val⁻¹ * (t.val.val * k.val)) * x := by group
      _ = x⁻¹ * t.val.val * x := by rw [← h]; group) q

@[simp] theorem orbitMap_mk (T : DivisionWeylTorus F D) (x : Dˣ) (t : T.regularPoints) :
    T.orbitMap (leftQuotientMap T.val x, t) = x⁻¹ * t.val.val * x := rfl

theorem isRegular_orbitMap (T : DivisionWeylTorus F D)
    (p : LeftQuotient T.val × T.regularPoints) : IsRegular F D (T.orbitMap p) := by
  obtain ⟨q, t⟩ := p
  induction q using Quotient.inductionOn with
  | h x =>
    change IsRegular F D (x⁻¹ * t.val.val * x)
    exact t.property.conjugate x

private theorem isConj_orbitMap (T : DivisionWeylTorus F D)
    (p : LeftQuotient T.val × T.regularPoints) :
    IsConj (T.orbitMap p) p.2.val.val := by
  obtain ⟨q, t⟩ := p
  induction q using Quotient.inductionOn with
  | h x =>
    refine isConj_iff.mpr ⟨x, ?_⟩
    change x * (x⁻¹ * t.val.val * x) * x⁻¹ = t.val.val
    group

private theorem centralizer_map_conj (x t : Dˣ) :
    (divisionCentralizer t).map (MulAut.conj x).toMonoidHom =
      divisionCentralizer (x * t * x⁻¹) := by
  ext z
  rw [Subgroup.mem_map_equiv, mem_centralizer_iff, mem_centralizer_iff]
  have h := Commute.conj_iff (a := (MulAut.conj x).symm z) (b := t) x
  change Commute ((MulAut.conj x) ((MulAut.conj x).symm z)) (x * t * x⁻¹) ↔ _ at h
  simpa only [MulEquiv.apply_symm_apply] using h.symm

/-- The Weyl image consists of the regular elements with centralizer conjugate to the torus. -/
theorem mem_range_orbitMap_iff (T : DivisionWeylTorus F D) {g : Dˣ} (hg : IsRegular F D g) :
    g ∈ range T.orbitMap ↔ ∃ x : Dˣ, (divisionCentralizer g).map (MulAut.conj x).toMonoidHom = T.val := by
  constructor
  · rintro ⟨⟨q, t⟩, rfl⟩
    induction q using Quotient.inductionOn with
    | h x =>
      use x
      change (divisionCentralizer (x⁻¹ * t.val.val * x)).map
        (MulAut.conj x).toMonoidHom = T.val
      rw [centralizer_map_conj,
        show x * (x⁻¹ * t.val.val * x) * x⁻¹ = t.val.val by group, T.centralizer_eq t]
  · rintro ⟨x, hx⟩
    rw [centralizer_map_conj] at hx
    have hmem : x * g * x⁻¹ ∈ T.val := hx ▸ self_mem_divisionCentralizer _
    have hreg : IsRegular F D (x * g * x⁻¹) := by simpa only [inv_inv] using hg.conjugate x⁻¹
    use (leftQuotientMap T.val x, ⟨⟨_, hmem⟩, hreg⟩)
    rw [orbitMap_mk]
    group

/-- The projection to the torus identifies the fiber with the conjugates of `g` in the torus. -/
private def orbitFiberEquivConjugates (T : DivisionWeylTorus F D) {g : Dˣ} (hg : IsRegular F D g) :
    {p // T.orbitMap p = g} ≃ {t : T.val // IsConj g t.val} := by
  let f (p : {p // T.orbitMap p = g}) : {t : T.val // IsConj g t.val} :=
    ⟨p.val.2.val, (congrArg (fun b => IsConj b p.val.2.val.val) p.property).mp
      (T.isConj_orbitMap p.val)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have ht : p.val.2 = q.val.2 := Subtype.ext
      (congrArg (fun z : {t : T.val // IsConj g t.val} => z.val) hpq)
    let x := p.val.1.out
    let y := q.val.1.out
    have hx : leftQuotientMap T.val x = p.val.1 := Quotient.out_eq _
    have hy : leftQuotientMap T.val y = q.val.1 := Quotient.out_eq _
    have heq : x⁻¹ * p.val.2.val.val * x = y⁻¹ * p.val.2.val.val * y := by
      rw [← T.orbitMap_mk x p.val.2, ← T.orbitMap_mk y p.val.2, hx, hy, p.property, ht, q.property]
    have hcomm : Commute (y * x⁻¹) p.val.2.val.val := by
      have he := congrArg (fun z => y * z * x⁻¹) heq
      simpa only [Commute, SemiconjBy, mul_assoc, mul_inv_cancel, mul_inv_cancel_left,
        mul_one] using he
    apply Subtype.ext
    refine Prod.ext ?_ ht
    rw [← hx, ← hy]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [← T.centralizer_eq p.val.2]
    exact (mem_centralizer_iff _ _).mpr hcomm
  · intro t
    obtain ⟨x, hx⟩ := isConj_iff.mp t.property
    have ht : IsRegular F D t.val.val := by
      rw [← hx]
      simpa only [inv_inv] using hg.conjugate x⁻¹
    let p : LeftQuotient T.val × T.regularPoints := (leftQuotientMap T.val x, ⟨t.val, ht⟩)
    have hp : T.orbitMap p = g := by
      change x⁻¹ * t.val.val * x = g
      rw [← hx]
      group
    exact ⟨⟨p, hp⟩, Subtype.ext rfl⟩

/-- Every nonempty Weyl fiber has the rational Weyl order. -/
theorem natCard_orbitFiber (T : DivisionWeylTorus F D) {g : Dˣ} (hg : g ∈ range T.orbitMap) :
    Nat.card {p // T.orbitMap p = g} = Nat.card T.RationalWeylGroup := by
  obtain ⟨p, rfl⟩ := hg
  let t := p.2
  have ht : IsConj (T.orbitMap p) t.val.val := T.isConj_orbitMap p
  let e₁ := T.orbitFiberEquivConjugates (T.isRegular_orbitMap p)
  let e₂ : {z : T.val // IsConj (T.orbitMap p) z.val} ≃ {z : T.val // IsConj t.val.val z.val} :=
    (Equiv.refl T.val).subtypeEquiv fun z => ⟨ht.symm.trans, ht.trans⟩
  have hcentral : Subgroup.centralizer ({t.val.val} : Set Dˣ) = T.val :=
    (divisionCentralizer_eq_centralizer _).symm.trans (T.centralizer_eq t)
  let e₃ : T.RationalWeylGroup ≃ {z : T.val // IsConj t.val.val z.val} := by
    have hc (a b : Subgroup.centralizer ({t.val.val} : Set Dˣ)) : Commute a.val b.val :=
      congrArg (fun z : T.val => z.val)
        (T.val_mul_comm ⟨_, hcentral ▸ a.property⟩ ⟨_, hcentral ▸ b.property⟩)
    let E (H : Subgroup Dˣ) :=
      ((Subgroup.normalizer (H : Set Dˣ)) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set Dˣ))) ≃
        {z : H // IsConj t.val.val z.val}
    exact (congrArg E hcentral).mp (centralizerNormalizerOrbitEquiv t.val.val hc)
  exact Nat.card_congr (e₁.trans (e₂.trans e₃.symm))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- The division Weyl order is finite by comparison with the split torus. -/
theorem finite_rationalWeylGroup (T : DivisionWeylTorus F D) : Finite T.RationalWeylGroup := by
  obtain ⟨γ, hγ, hT⟩ := T.property
  obtain ⟨g, h⟩ := exists_corresponds F D γ hγ
  let S : WeylTorus F (reducedDegree F D) := ⟨glCentralizer g, g, h.1.1, rfl⟩
  let : Finite S.RationalWeylGroup := S.finite_rationalWeylGroup
  let Q (H : Subgroup Dˣ) :=
    (Subgroup.normalizer (H : Set Dˣ)) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set Dˣ))
  have hQ : Finite (Q (divisionCentralizer γ)) :=
    Finite.of_equiv S.RationalWeylGroup h.rationalWeylGroupEquiv
  exact (congrArg (fun H => Finite (Q H)) hT).mp hQ

/-- The finite rational Weyl group has positive order. -/
theorem natCard_rationalWeylGroup_pos (T : DivisionWeylTorus F D) : 0 < Nat.card T.RationalWeylGroup := by
  let := T.finite_rationalWeylGroup
  exact Nat.card_pos

end DivisionWeylTorus

end Langlands.JacquetLanglands
