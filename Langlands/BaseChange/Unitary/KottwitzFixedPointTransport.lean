import Langlands.BaseChange.Unitary.KottwitzCyclicExtension
import Langlands.BaseChange.Unitary.KottwitzFixedCosets

/-! Multiplication and conjugation by the witness on the two fixed-point sets. -/

namespace Langlands.BaseChange.Unitary

open Langlands.TraceFormula KottwitzCyclic

universe u

variable {A : Type u} [Group A]

namespace KottwitzLevel

variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

local notation "ι" => base D.σ
local notation "s" => cycle D.σ
local notation "X" => A ⧸ D.KL

@[instance_reducible] private def cosetAction : MulAction (Extension D.σ) X where
  smul g q := g.left • cosetAut (D.σ ^ g.right.toAdd) D.KL (aut_zpow_mem_iff D.stable _) q
  one_smul q := QuotientGroup.induction_on q fun x => by
    change (QuotientGroup.mk (1 * (D.σ ^ (0 : ℤ)) x) : X) = QuotientGroup.mk x
    simp
  mul_smul g h q := QuotientGroup.induction_on q fun x => by
    change (QuotientGroup.mk ((g.left * (D.σ ^ g.right.toAdd) h.left) *
      (D.σ ^ (g.right.toAdd + h.right.toAdd)) x) : X) =
      QuotientGroup.mk (g.left * (D.σ ^ g.right.toAdd) (h.left * (D.σ ^ h.right.toAdd) x))
    simp only [map_mul, zpow_add, MulAut.mul_apply, mul_assoc]

private theorem cosetAction_smul_base (z : A) (q : X) :
    letI := D.cosetAction
    ι z • q = z • q := by
  let := D.cosetAction
  refine QuotientGroup.induction_on q fun x => ?_
  change (QuotientGroup.mk (z * (D.σ ^ (0 : ℤ)) x) : X) = QuotientGroup.mk (z * x)
  simp

private theorem cosetAction_smul_word_mk (z x : A) (n : ℤ) :
    letI := D.cosetAction
    word D.σ z n • (QuotientGroup.mk x : X) = QuotientGroup.mk (z * (D.σ ^ n) x) := rfl

private theorem cosetAction_smul_cycle (n : ℤ) (q : X) :
    letI := D.cosetAction
    s n • q = cosetAut (D.σ ^ n) D.KL (aut_zpow_mem_iff D.stable _) q := by
  let := D.cosetAction
  change (1 : A) • cosetAut _ _ _ q = _
  exact one_smul _ _

private theorem fixedPair_conj_iff {Y : Type*} [MulAction (Extension D.σ) Y]
    {γ : D.G} {δ : D.GE} {c : A} (hc : D.correspondsThrough t γ δ c) (q : Y) :
    (ι (γ : A) • q = q ∧ s 1 • q = q) ↔
    (s D.l • (ι c • q) = ι c • q ∧ word D.σ (δ : A) t.j • (ι c • q) = ι c • q) := by
  have transport (g : Extension D.σ) :
      MulAut.conj (ι c) g ∈ MulAction.stabilizer (Extension D.σ) (ι c • q) ↔ g • q = q := by
    change MulAut.conj (ι c) g • (ι c • q) = ι c • q ↔ _
    rw [← mul_smul, MulAut.conj_apply,
      show ι c * g * (ι c)⁻¹ * ι c = ι c * g by group, mul_smul, smul_left_cancel_iff]
  have he := D.conjugatedPair_mem_iff t hc (MulAction.stabilizer (Extension D.σ) (ι c • q))
  rw [transport, transport] at he
  exact he

private theorem mem_fixedCosetImage_iff {H : Subgroup A} (θ : H →* H) (δ : H) (P : X → Prop)
    (hP : ∀ x : H, P (QuotientGroup.mk (x : A)) ↔ twistedConj θ x δ ∈ D.KL.comap H.subtype)
    (q : X) :
    q ∈ Set.range (fun x : twistedFixedCosets θ δ (D.KL.comap H.subtype) =>
      cosetEmbedding D.KL H x.val) ↔ P q ∧ q ∈ Set.range (cosetEmbedding D.KL H) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy, hy'⟩ := x.property
    refine ⟨?_, ⟨x.val, rfl⟩⟩
    change P (cosetEmbedding D.KL H x.val)
    rw [← hy, cosetEmbedding_mk]
    exact (hP y).mpr hy'
  · rintro ⟨h, x, rfl⟩
    refine QuotientGroup.induction_on x (fun y hy => ?_) h
    rw [cosetEmbedding_mk] at hy
    exact ⟨⟨QuotientGroup.mk y, ⟨y, rfl, (hP y).mp hy⟩⟩, rfl⟩

private theorem mem_ordinaryCosetImage_iff (γ : D.G) (q : X) :
    letI := D.cosetAction
    q ∈ Set.range (fun x : D.ordinaryFixedCosets γ => cosetEmbedding D.KL D.G x.val) ↔
      ι (γ : A) • q = q ∧ s 1 • q = q := by
  let := D.cosetAction
  rw [D.mem_fixedCosetImage_iff _ _ (fun x => ι (γ : A) • x = x) ?_,
    ← (fixedCosets_eq D).1, D.cosetAction_smul_cycle]
  · simp only [zpow_one, Set.mem_ofPred_eq]
  · intro x
    rw [D.cosetAction_smul_base, MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm,
      QuotientGroup.eq, ← mul_assoc]
    exact Iff.rfl

private theorem mem_twistedCosetImage_iff (δ : D.GE) (q : X) :
    letI := D.cosetAction
    q ∈ Set.range (fun x : D.twistedCosets t δ => cosetEmbedding D.KL D.GE x.val) ↔
      s D.l • q = q ∧ word D.σ (δ : A) t.j • q = q := by
  let := D.cosetAction
  rw [D.mem_fixedCosetImage_iff _ _ (fun x => word D.σ (δ : A) t.j • x = x) ?_,
    ← (fixedCosets_eq D).2, D.cosetAction_smul_cycle]
  · simp only [zpow_natCast, Set.mem_ofPred_eq, and_comm]
  · intro x
    rw [D.cosetAction_smul_word_mk, eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact Iff.rfl

private theorem commute_base_word_iff (z x : A) (n : ℤ) :
    Commute (ι z) (word D.σ x n) ↔ z⁻¹ * x * (D.σ ^ n) z = x := by
  change word D.σ z 0 * word D.σ x n = word D.σ x n * word D.σ z 0 ↔ _
  simp only [word_mul, zpow_zero, MulAut.one_apply, zero_add, add_zero]
  constructor
  · intro h
    have hl := congrArg SemidirectProduct.left h
    simp only [word_left] at hl
    rw [mul_assoc, ← hl, inv_mul_cancel_left]
  · intro h
    apply congrArg (fun y => word D.σ y n)
    calc z * x = z * (z⁻¹ * x * (D.σ ^ n) z) := congrArg (z * ·) h.symm
      _ = x * (D.σ ^ n) z := by group

private theorem conj_base (c z : A) :
    MulAut.conj (ι c) (ι z) = ι (c * z * c⁻¹) := by simp [MulAut.conj_apply]

private theorem conj_centralizer_iff {γ : D.G} {δ : D.GE} {c : A}
    (hc : D.correspondsThrough t γ δ c) (z : A) :
    let w := c * z * c⁻¹
    ((z⁻¹ * (γ : A) * z = (γ : A)) ∧ D.σ z = z) ↔
      ((D.σ ^ D.l) w = w ∧ w⁻¹ * (δ : A) * (D.σ ^ t.j) w = (δ : A)) := by
  let e := MulAut.conj (ι c)
  let w := c * z * c⁻¹
  have hez : e (ι z) = ι w := D.conj_base c z
  have he (g : Extension D.σ) :
      e g ∈ Subgroup.centralizer {ι w} ↔ Commute (ι z) g := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← hez, ← map_mul, ← map_mul, e.injective.eq_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have h := D.conjugatedPair_mem_iff t hc (Subgroup.centralizer {ι w})
  change (e (ι (γ : A)) ∈ _ ∧ e (s 1) ∈ _) ↔ _ at h
  have hw (g : Extension D.σ) : g ∈ Subgroup.centralizer {ι w} ↔ Commute (ι w) g :=
    Subgroup.mem_centralizer_singleton_iff.trans ⟨Eq.symm, Eq.symm⟩
  rw [he, he, hw, hw] at h
  change (Commute (ι z) (word D.σ (γ : A) 0) ∧ Commute (ι z) (s 1)) ↔
    (Commute (ι w) (s D.l) ∧ Commute (ι w) (word D.σ (δ : A) t.j)) at h
  simpa only [D.commute_base_word_iff, commute_base_cycle_iff, zpow_zero, MulAut.one_apply,
    zpow_one, zpow_natCast] using h

/-- Conjugation by the witness on the two (twisted) centralizers. -/
def centralizerEquiv {γ : D.G} {δ : D.GE} {c : A}
    (hc : D.correspondsThrough t γ δ c) : D.ordinaryCentralizer γ ≃* D.centralizer t δ where
  toFun h := by
    let z : A := h.val.val
    have hz : z⁻¹ * (γ : A) * z = (γ : A) := congrArg Subtype.val h.property
    have hw := (D.conj_centralizer_iff t hc z).mp ⟨hz, h.val.property⟩
    exact ⟨⟨c * z * c⁻¹, hw.1⟩, Subtype.ext hw.2⟩
  invFun h := by
    let z := c⁻¹ * ((h : D.GE) : A) * c
    have he : c * z * c⁻¹ = ((h : D.GE) : A) := by dsimp [z]; group
    have hh := D.conj_centralizer_iff t hc z
    dsimp only at hh
    rw [he] at hh
    have hz := hh.mpr ⟨h.val.property, congrArg Subtype.val h.property⟩
    exact ⟨⟨z, hz.2⟩, Subtype.ext hz.1⟩
  left_inv h := by apply Subtype.ext; apply Subtype.ext; change c⁻¹ * (c * h.val.val * c⁻¹) * c = _; group
  right_inv h := by apply Subtype.ext; apply Subtype.ext; change c * (c⁻¹ * h.val.val * c) * c⁻¹ = _; group
  map_mul' h k := by
    apply Subtype.ext
    apply Subtype.ext
    change c * (h.val.val * k.val.val) * c⁻¹ = (c * h.val.val * c⁻¹) * (c * k.val.val * c⁻¹)
    group

@[simp] theorem centralizerEquiv_apply {γ : D.G} {δ : D.GE} {c : A}
    (hc : D.correspondsThrough t γ δ c) (h : D.ordinaryCentralizer γ) :
    ((D.centralizerEquiv t hc h : D.GE) : A) = c * h.val.val * c⁻¹ := rfl

private theorem cosetEmbedding_fixedCosets_smul {H : Subgroup A} {θ : H →* H} {δ : H}
    (h : twistedCentralizer θ δ) (x : twistedFixedCosets θ δ (D.KL.comap H.subtype)) :
    cosetEmbedding D.KL H (h • x).val = (h.val : A) • cosetEmbedding D.KL H x.val := by
  obtain ⟨y, hy, _⟩ := x.property
  change cosetEmbedding D.KL H (h.val • x.val) = _
  rw [← hy, MulAction.Quotient.smul_mk, cosetEmbedding_mk, cosetEmbedding_mk]
  rfl

/-- The bijection on fixed cosets intertwines the centralizer actions. -/
theorem fixedPointTransport_of_corresponds {γ : D.G} {δ : D.GE} {c : A}
    (hc : D.correspondsThrough t γ δ c) : D.fixedPointTransport t γ δ c := by
  let iF (x : D.ordinaryFixedCosets γ) := cosetEmbedding D.KL D.G x.val
  let iE (x : D.twistedCosets t δ) := cosetEmbedding D.KL D.GE x.val
  have hiF : Function.Injective iF := (cosetEmbedding D.KL D.G).injective.comp Subtype.val_injective
  have hiE : Function.Injective iE := (cosetEmbedding D.KL D.GE).injective.comp Subtype.val_injective
  let p : X ≃ X := MulAction.toPerm c
  have hp (q : X) : q ∈ Set.range iF ↔ p q ∈ Set.range iE := by
    let := D.cosetAction
    change q ∈ Set.range iF ↔ c • q ∈ Set.range iE
    rw [D.mem_ordinaryCosetImage_iff, ← D.cosetAction_smul_base, D.mem_twistedCosetImage_iff]
    exact D.fixedPair_conj_iff t hc q
  let r := p.subtypeEquiv hp
  let iFEq := Equiv.ofInjective iF hiF
  let iEEq := Equiv.ofInjective iE hiE
  let e := iFEq.trans (r.trans iEEq.symm)
  have he (x : D.ordinaryFixedCosets γ) : iE (e x) = c • iF x :=
    congrArg Subtype.val (iEEq.apply_symm_apply (r (iFEq x)))
  refine ⟨e, D.centralizerEquiv t hc, he, D.centralizerEquiv_apply t hc, ?_⟩
  intro h x
  apply hiE
  rw [he]
  change c • cosetEmbedding D.KL D.G (h • x).val =
    cosetEmbedding D.KL D.GE (D.centralizerEquiv t hc h • e x).val
  rw [D.cosetEmbedding_fixedCosets_smul, D.cosetEmbedding_fixedCosets_smul,
    D.centralizerEquiv_apply]
  change c • (h.val.val • iF x) = (c * h.val.val * c⁻¹) • iE (e x)
  rw [he, ← mul_smul, ← mul_smul]
  congr 1
  group

end KottwitzLevel

end Langlands.BaseChange.Unitary
