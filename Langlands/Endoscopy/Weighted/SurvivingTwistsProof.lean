import Langlands.Endoscopy.Weighted.SurvivingTwists
import Langlands.Endoscopy.Weighted.IntegralTwistClassesProof
import Mathlib.GroupTheory.DoubleCoset

/-! # The rational component index of each surviving twist -/

namespace Langlands.Endoscopy.Weighted

open TwistedConjugacy Langlands.GroupTheory

universe u v w r c i
variable {G : Type u} {X : Type v} {Γ : Type w} {R : Type r} {C : Type c} {Y : Type i}
  [Group G] [Group Γ] [MulDistribMulAction Γ G] [Group R] [CommGroup C]
  {B : TwistedSpace G X} {M I N K : Subgroup G} {η ξ : X} {U : Set X}

namespace IntegralTwistModel

variable (D : IntegralTwistModel Γ B M I N K ξ U C)

/-- The fixed component of an integral lift can be preserved while correcting
its Frobenius defect in the kernel. -/
private lemma fixed_lift (c : C) (hc : D.σ c = c) :
    ∃ a : I, a.val ∈ fixedGroup Γ G ∧ D.q a = c := by
  let J := I.subgroupOf K
  let p := integralComponentMap K D.q
  obtain ⟨a, ha, _⟩ := D.components.lift c
  let d : J := (⟨D.φ a.val, D.components.stable a⟩ : J)⁻¹ * a
  have hd : p d = 1 := by
    unfold d p
    rw [map_mul, map_inv, D.components.equivariant, ha, hc, inv_mul_cancel]
  obtain ⟨b, hb, he⟩ := D.components.lang d hd ⟨a.val, rfl⟩
  have hf : D.φ (a * b⁻¹).val = (a * b⁻¹).val := by
    change (D.φ b.val)⁻¹ * b.val = (D.φ a.val)⁻¹ * a.val at he
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, eq_mul_inv_iff_mul_eq,
      mul_assoc, he]
    group
  refine ⟨⟨(a * b⁻¹).val.val, (a * b⁻¹).property⟩, D.fixed _ hf, ?_⟩
  change integralComponentMap K D.q (a * b⁻¹) = c
  rw [map_mul, map_inv, ha, hb, inv_one, mul_one]

/-- The full rational subgroup has component image `C^σ`. -/
private lemma fixed_image :
    ((fixedGroup Γ G).subgroupOf I).map D.q = (twistChange D.σ).ker := by
  ext c
  rw [Subgroup.mem_map, MonoidHom.mem_ker]
  change _ ↔ c * (D.σ c)⁻¹ = 1
  rw [mul_inv_eq_one, eq_comm]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h : D.F • a.val = a.val := ha D.F
    rw [← D.equivariant a, show (⟨_, D.stable D.F a⟩ : I) = a from Subtype.ext h]
  · exact D.fixed_lift c

private lemma rational_index [Finite C] :
    N.relIndex (fixedGroup Γ G ⊓ I) = Nat.card (TwistCoinvariants D.σ) := by
  conv_lhs => rw [← D.connected]
  rw [← Subgroup.subgroupOf_map_subtype,
    Subgroup.relIndex_map_map_of_injective _ _ I.subtype_injective,
    Subgroup.relIndex_ker, D.fixed_image]
  exact (Subgroup.index_range (f := twistChange D.σ)).symm

private abbrev Twist := IntegralTwist D.φ (I.subgroupOf K)

private def defect (y : D.Twist) : I :=
  ⟨((D.φ y.val)⁻¹ * y.val).val, y.property⟩

private lemma defect_val (y : D.Twist) :
    (D.defect y).val = (D.F • y.val.val)⁻¹ * y.val.val := by
  change (D.φ y.val).val⁻¹ * y.val.val = _
  rw [D.frob]

/-- A geometric right multiplier need not belong to `K`. Its component still
computes the change of the Frobenius defect. -/
private lemma same_of_geometric [Finite C] (y z : D.Twist) {g : G}
    (hg : g ∈ fixedGroup Γ G) (b : I) (hz : z.val.val = g * y.val.val * b.val) :
    SameIntegralTwist D.φ (I.subgroupOf K) y z := by
  have he : D.defect z = (⟨D.F • b.val, D.stable D.F b⟩ : I)⁻¹ * D.defect y * b := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, D.defect_val, D.defect_val,
      hz, smul_mul', smul_mul', hg D.F]
    group
  apply ((integralTwistClasses.{u, c, 0} _ _ _ _ D.components).1 y z).mp
  change (↑(D.q (D.defect y)) : TwistCoinvariants D.σ) = ↑(D.q (D.defect z))
  rw [QuotientGroup.eq]
  refine ⟨D.q b, ?_⟩
  rw [he, map_mul, map_mul, map_inv, D.equivariant]
  change D.q b * (D.σ (D.q b))⁻¹ = _
  rw [eq_comm, inv_mul_eq_iff_eq_mul]
  ac_rfl

end IntegralTwistModel

namespace SurvivingTwists

private abbrev transport (a : G) (A : Subgroup G) := A.map (MulAut.conj a).toMonoidHom

/-- A fixed left multiplier conjugates both subgroups and preserves the fixed group. -/
private lemma change_index {j : R →* G} (hj : j.range = fixedGroup Γ G)
    {g : G} (hg : g ∈ fixedGroup Γ G) (y : G) (I N : Subgroup G) :
    (rationalTwistSubgroup j N y).relIndex (rationalTwistSubgroup j I y) =
      (transport (g * y) N).relIndex (fixedGroup Γ G ⊓ transport (g * y) I) := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj g).injective
  have hfix : (fixedGroup Γ G).map f = fixedGroup Γ G :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hg)
  have hc : f.comp (MulAut.conj y).toMonoidHom = (MulAut.conj (g * y)).toMonoidHom := by
    ext x
    change g * (y * x * y⁻¹) * g⁻¹ = g * y * x * (g * y)⁻¹
    group
  unfold rationalTwistSubgroup transport
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, hj,
    ← Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.map_inf _ _ _ hf,
    hfix, Subgroup.map_map, Subgroup.map_map, hc]

private lemma fixed_mul {x g : G} (hx : x ∈ twistLocus Γ M I)
    (hg : g ∈ M ⊓ fixedGroup Γ G) : g * x ∈ twistLocus Γ M I := by
  refine ⟨M.mul_mem hg.1 hx.1, fun γ => ?_⟩
  rw [smul_mul', hg.2 γ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hx.2 γ

/-- Changing the base point from `η` to `a η a⁻¹` transports the defect condition. -/
private lemma mul_defect_iff {a : G} (ha : a ∈ twistLocus Γ M I) (x : G) (γ : Γ) :
    (γ • (x * a))⁻¹ * (x * a) ∈ I ↔ (γ • x)⁻¹ * x ∈ transport a I := by
  have he : (γ • (x * a))⁻¹ * (x * a) =
      ((γ • a)⁻¹ * a) * (a⁻¹ * ((γ • x)⁻¹ * x) * a) := by rw [smul_mul']; group
  rw [he, I.mul_mem_cancel_left (ha.2 γ), transport, Subgroup.mem_map_equiv]
  rfl

variable {a : G} (D : IntegralTwistModel Γ B M (transport a I) (transport a N) K
  (B.conj a⁻¹ η) U C)

/-- Equality in the original geometric double quotient detects integral equivalence. -/
private lemma same_iff [Finite C] (hK : K ≤ M) (y z : D.Twist) :
    SameIntegralTwist D.φ ((transport a I).subgroupOf K) y z ↔
      DoubleCoset.mk (M ⊓ fixedGroup Γ G) I (y.val.val * a) =
        DoubleCoset.mk (M ⊓ fixedGroup Γ G) I (z.val.val * a) := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨g, b, hg, hz⟩
    have hb : b.val.val ∈ transport a I := b.property
    obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp hb
    change a * d * a⁻¹ = b.val.val at he
    refine ⟨g.val, ⟨hK g.property, D.fixed _ hg⟩, d, hd, ?_⟩
    rw [hz, Subgroup.coe_mul, Subgroup.coe_mul, ← he]
    group
  · rintro ⟨g, hg, d, hd, hz⟩
    apply D.same_of_geometric y z hg.2 ⟨_, Subgroup.mem_map.mpr ⟨d, hd, rfl⟩⟩
    change z.val.val = g * y.val.val * (a * d * a⁻¹)
    rw [← mul_assoc, ← mul_assoc, mul_assoc g y.val.val, ← hz, mul_inv_cancel_right]

/-- Support produces an integral representative of each surviving double class. -/
private lemma integral_rep (ha : a ∈ twistLocus Γ M I) {x : G}
    (hx : x ∈ twistLocus Γ M I) (hs : twistSurvives Γ B M η U x) :
    ∃ y : D.Twist, DoubleCoset.mk (M ⊓ fixedGroup Γ G) I x =
      DoubleCoset.mk (M ⊓ fixedGroup Γ G) I (y.val.val * a) := by
  obtain ⟨g, hg, hU⟩ := hs
  have h := fixed_mul hx hg
  have hmem : B.conj (g * x * a⁻¹)⁻¹ (B.conj a⁻¹ η) ∈ U := by
    rw [← B.conj_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]
    exact hU
  obtain ⟨k, hk, b, hb, he⟩ := D.support _ (M.mul_mem h.1 (M.inv_mem ha.1)) hmem
  have hb' : b ∈ transport a I := by
    rw [← D.connected] at hb
    obtain ⟨z, _, rfl⟩ := Subgroup.mem_map.mp hb
    exact z.property
  have hd : (D.F • (k * b))⁻¹ * (k * b) ∈ transport a I := by
    apply (mul_defect_iff ha _ _).mp
    rw [← he, inv_mul_cancel_right]
    exact h.2 _
  have hk' : (D.F • k)⁻¹ * k ∈ transport a I := by
    have heq : (D.F • k)⁻¹ * k = D.F • b * ((D.F • (k * b))⁻¹ * (k * b)) * b⁻¹ := by
      rw [smul_mul']; group
    rw [heq]
    exact (transport a I).mul_mem ((transport a I).mul_mem (D.stable D.F ⟨b, hb'⟩) hd)
      ((transport a I).inv_mem hb')
  let y : K := ⟨k, hk⟩
  have hy : (D.φ y)⁻¹ * y ∈ (transport a I).subgroupOf K := by
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, D.frob]
    exact hk'
  obtain ⟨d, hd, hd'⟩ := Subgroup.mem_map.mp hb'
  change a * d * a⁻¹ = b at hd'
  refine ⟨⟨y, hy⟩, DoubleCoset.eq.mpr ⟨g, hg, d⁻¹, I.inv_mem hd, ?_⟩⟩
  change k * a = g * x * d⁻¹
  rw [← hd'] at he
  rw [mul_inv_eq_iff_eq_mul.mp he]
  group

variable {t : Y → G}

/-- An integral twist gives a surviving original representative. -/
private lemma surviving_rep (ha : a ∈ twistLocus Γ M I) (hK : K ≤ M)
    (hI : I ≤ B.centralizer η) (ht : TwistRepresentatives Γ M I t) (y : D.Twist) :
    ∃ l : {l // twistSurvives Γ B M η U (t l)},
      DoubleCoset.mk (M ⊓ fixedGroup Γ G) I (t l.val) =
        DoubleCoset.mk (M ⊓ fixedGroup Γ G) I (y.val.val * a) := by
  have hd : (D.F • y.val.val)⁻¹ * y.val.val ∈ transport a I := by
    rw [← D.defect_val]
    exact (D.defect y).property
  have hy : y.val.val * a ∈ twistLocus Γ M I :=
    ⟨M.mul_mem (hK y.val.property) ha.1, fun γ => (mul_defect_iff ha _ γ).mpr (D.defects _ hd γ)⟩
  obtain ⟨l, g, hg, d, hd, he⟩ := ht.covers _ hy
  refine ⟨⟨l, g, hg, ?_⟩, DoubleCoset.eq.mpr ⟨g, hg, d, hd, he⟩⟩
  have hu := D.integral y.val
  have hc : B.conj d⁻¹ η = η := hI (I.inv_mem hd)
  rw [← B.conj_mul, ← mul_inv_rev, he, mul_inv_rev, B.conj_mul, hc] at hu
  exact hu

/-- The family obtained by applying support is exhaustive and separated,
so the integral classification counts the survivors. -/
private lemma count [Finite C] (ha : a ∈ twistLocus Γ M I) (hK : K ≤ M)
    (hI : I ≤ B.centralizer η) (ht : TwistRepresentatives Γ M I t) :
    let S := {l // twistSurvives Γ B M η U (t l)}
    Finite S ∧ Nat.card S = Nat.card (TwistCoinvariants D.σ) := by
  intro S
  choose f hf using fun l : S => integral_rep D ha (ht.mem l.val) l.property
  have covers : ∀ y : D.Twist, ∃ l : S,
      SameIntegralTwist D.φ ((transport a I).subgroupOf K) (f l) y := by
    intro y
    obtain ⟨l, hl⟩ := surviving_rep D ha hK hI ht y
    exact ⟨l, (same_iff D hK _ _).mpr ((hf l).symm.trans hl)⟩
  have separates : ∀ l m : S,
      SameIntegralTwist D.φ ((transport a I).subgroupOf K) (f l) (f m) → l = m := by
    intro l m h
    have he := (hf l).trans (((same_iff D hK _ _).mp h).trans (hf m).symm)
    obtain ⟨g, hg, d, hd, he'⟩ := DoubleCoset.eq.mp he
    exact Subtype.ext (ht.separates _ _ _ hg _ hd he')
  obtain ⟨hbij, hfin, _⟩ := (integralTwistClasses.{u, c, i} _ _ _ _ D.components).2
    f covers separates
  exact ⟨hfin, Nat.card_eq_of_bijective _ hbij⟩

end SurvivingTwists

/-- At every surviving representative, the rational component index counts
all surviving double classes. The set of survivors is always finite. -/
theorem survivingTwists : SurvivingTwistsStatement.{u, v, w, r, c, i} := by
  intro G X Γ R C Y _ _ _ _ _ _ B j M I N K η U t _inj hj _hIM hI hK ht model surviving
  have at_survivor (l : Y) (hl : surviving l) :
      Finite {m // surviving m} ∧ (rationalTwistSubgroup j N (t l)).relIndex
        (rationalTwistSubgroup j I (t l)) = Nat.card {m // surviving m} := by
    obtain ⟨g, hg, hu⟩ := hl
    have ha := SurvivingTwists.fixed_mul (ht.mem l) hg
    obtain ⟨D⟩ := model _ ha hu
    obtain ⟨hfin, hcount⟩ := SurvivingTwists.count D ha hK hI ht
    refine ⟨hfin, ?_⟩
    exact (SurvivingTwists.change_index hj hg.2 _ _ _).trans (D.rational_index.trans hcount.symm)
  refine ⟨?_, fun l hl => (at_survivor l hl).2⟩
  rcases isEmpty_or_nonempty {l // surviving l} with h | ⟨⟨l, hl⟩⟩
  · infer_instance
  · exact (at_survivor l hl).1

end Langlands.Endoscopy.Weighted
