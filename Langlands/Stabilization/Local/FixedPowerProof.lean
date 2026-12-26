import Langlands.Stabilization.Local.FixedPower
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof

/-! # Fixed powers and characters of the first torus -/

noncomputable section

namespace Langlands.Stabilization.Local.FixedPower

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms DualTwist Multiplicative
open private log_vanishing from Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof

universe u v

variable {D : BasedDatum.{0,0,0}} {Γ : Type u} [Group Γ]

private def changes (a : D.datum.Aut) (A : AddSubgroup D.Y) : AddSubgroup D.Y :=
  A.map (AddMonoidHom.id _ - a.coweightMap.toAddMonoidHom)

private theorem changes_test (a : D.datum.Aut) (A : AddSubgroup D.Y) (t : DualTorus D) :
    t ∈ latticeAnnihilator (changes a A) ↔
      t / dualAction D a t ∈ latticeAnnihilator A := by
  have he (y : D.Y) :
      t (ofAdd ((AddMonoidHom.id D.Y - a.coweightMap.toAddMonoidHom) y)) =
        (t / dualAction D a t) (ofAdd y) := by
    change t (ofAdd (y - a.coweightMap y)) = _
    rw [ofAdd_sub, map_div]
    rfl
  constructor
  · intro h y hy
    exact (he y.toAdd).symm.trans (h _ ⟨y.toAdd, hy, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, heq⟩ := hy
    change t (ofAdd y.toAdd) = 1
    rw [← heq, he]
    exact h _ hx

variable (D) (θ : basedAutomorphisms D.datum D.base)

private def firstLattice := latticeSaturation (changes θ.val ⊤)

private theorem first_eq : neutral D θ = latticeAnnihilator (firstLattice D θ) := by
  have h : (difference D θ).ker = latticeAnnihilator (changes θ.val ⊤) := by
    ext t
    rw [changes_test]
    constructor
    · intro ht
      have he : t / dualAction D θ.val t = 1 := ht
      rw [he]
      exact Subgroup.one_mem _
    · intro ht
      exact MonoidHom.ext fun y => ht y (AddSubgroup.mem_top y.toAdd)
  rw [neutral, h, dualNeutral_latticeAnnihilator]
  rfl

private theorem open_kernel {L : Type v} [Group L] [TopologicalSpace L]
    [NonarchimedeanGroup L] (χ : L →ₜ* First D θ) :
    IsOpen (χ.toMonoidHom.ker : Set L) := by
  let A := firstLattice D θ
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian A.toIntSubmodule
  have hA : (Submodule.span ℤ (s : Set D.Y)).toAddSubgroup = A :=
    congrArg Submodule.toAddSubgroup hs
  have he (t : DualTorus D) : t ∈ neutral D θ ↔ ∀ i ∈ s, t (ofAdd i) = 1 := by
    rw [first_eq]
    change t ∈ latticeAnnihilator A ↔ _
    rw [← hA, mem_latticeAnnihilator_span]
    rfl
  let ev (i : s) : DualTorus D →* ℂˣ :=
    { toFun := (· (ofAdd i.val)), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let e (i : s) := QuotientGroup.lift (neutral D θ) (ev i)
    (fun t ht => (he t).mp ht i i.property)
  have ce (i : s) : Continuous (e i) := by
    apply (QuotientGroup.isQuotientMap_mk (neutral D θ)).continuous_iff.mpr
    exact (continuous_apply i.val).comp
      (show Continuous (evaluation D) from continuous_induced_dom)
  have hker : (χ.toMonoidHom.ker : Set L) =
      ⋂ i : s, (((e i).comp χ.toMonoidHom).ker : Set L) := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (neutral D θ) (χ.toMonoidHom x)
    rw [← ht, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, he]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [hker]
  exact isOpen_iInter_of_finite fun i =>
    Langlands.isOpen_ker_of_continuous_complex_character _ ((ce i).comp χ.continuous)

private def constraints (σ : Γ →* D.datum.Aut) : AddSubgroup D.Y :=
  changes θ.val (D.datum.corootSpan ℤ).toAddSubgroup ⊔
    ⨆ g : Γ, changes (σ g) (firstLattice D θ)

private theorem annihilator_le (A : AddSubgroup D.Y) (t : DualTorus D) :
    t ∈ latticeAnnihilator A ↔ A ≤ t.toAdditiveRight.ker := by
  exact ⟨fun h y hy => h (ofAdd y) hy, fun h y hy => h (show y.toAdd ∈ A from hy)⟩

private theorem constraint_test (σ : Γ →* D.datum.Aut)
    (hσ : ∀ g, Commute (σ g) θ.val) (t : DualTorus D) :
    t ∈ latticeAnnihilator (constraints D θ σ) ↔
      (terms D θ σ hσ).d (project D θ t) = 1 ∧
      ∀ g, (terms D θ σ hσ).first g (project D θ t) = project D θ t := by
  rw [annihilator_le, constraints, sup_le_iff, iSup_le_iff]
  apply and_congr
  · rw [← annihilator_le, changes_test, ← dualCentre_eq_latticeAnnihilator]
    exact (QuotientGroup.eq_one_iff _).symm
  · apply forall_congr'
    intro g
    rw [← annihilator_le, changes_test, ← first_eq]
    exact (QuotientGroup.eq_iff_div_mem (N := neutral D θ) (x := t)
      (y := dualAction D (σ g) t)).symm.trans eq_comm

private theorem interpolate (A : AddSubgroup D.Y) (t : DualTorus D)
    (ht : t ∈ latticeAnnihilator A) (a : ℂˣ) (ha : ‖(a : ℂ)‖ ≠ 1) :
    let n := A.relIndex (latticeSaturation A)
    ∃ f : ℂˣ →ₜ* DualTorus D, (∀ b, f b ∈ latticeAnnihilator A) ∧ f a ^ n = t ^ n := by
  intro n
  have hn : n ≠ 0 := (isFiniteRelIndex_latticeSaturation A).relIndex_ne_zero
  have ht' : t ^ n ∈ latticeAnnihilator (latticeSaturation A) := by
    intro y hy
    have hm := A.nsmul_relIndex_mem (show y.toAdd ∈ latticeSaturation A from hy)
    rw [MonoidHom.pow_apply, ← map_pow, ← ofAdd_toAdd y, ← ofAdd_nsmul]
    exact ht _ hm
  obtain ⟨l, hl, he⟩ := log_vanishing D A _ ht'
  let r (b : ℂˣ) : ℂ := (Real.log ‖(b : ℂ)‖ : ℂ)
  have cr : Continuous r :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp Units.continuous_val).log
      (fun b => norm_ne_zero_iff.mpr b.ne_zero))
  have hr : r a ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_ne_zero_of_pos_of_ne_one (norm_pos_iff.mpr a.ne_zero) ha)
  let c (b : ℂˣ) := r b / r a / n
  let F (b : ℂˣ) : DualTorus D :=
    Complex.expMonoidHom.toHomUnits.comp (c b • l).toAddMonoidHom.toMultiplicative
  have cF : Continuous F := by
    apply (continuous_induced_rng (f := evaluation D)).mpr
    refine continuous_pi fun y => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun b => Complex.exp (c b * l y))
    exact Complex.continuous_exp.comp (((cr.div_const _).div_const _).mul continuous_const)
  let f : ℂˣ →ₜ* DualTorus D := {
    toFun := F
    continuous_toFun := cF
    map_one' := by
      refine MonoidHom.ext fun y => Units.ext ?_
      change Complex.exp (c 1 * l y.toAdd) = 1
      simp [c, r]
    map_mul' := by
      intro b d
      have hmul : c (b * d) = c b + c d := by
        simp only [c, r, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr b.ne_zero)
          (norm_ne_zero_iff.mpr d.ne_zero), Complex.ofReal_add, add_div]
      refine MonoidHom.ext fun y => Units.ext ?_
      change Complex.exp (c (b * d) * l y.toAdd) =
        Complex.exp (c b * l y.toAdd) * Complex.exp (c d * l y.toAdd)
      rw [hmul, add_mul, Complex.exp_add] }
  refine ⟨f, ?_, ?_⟩
  · intro b y hy
    apply Units.ext
    change Complex.exp (c b * l y.toAdd) = 1
    rw [hl y.toAdd hy, mul_zero, Complex.exp_zero]
  · have hca : (n : ℂ) * c a = 1 := by
      unfold c
      rw [div_self hr, one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    refine MonoidHom.ext fun y => Units.ext ?_
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    change Complex.exp (c a * l y.toAdd) ^ n = ((t ^ n) y : ℂ)
    rw [← Complex.exp_nat_mul, ← mul_assoc, hca, one_mul, he, ofAdd_toAdd]

theorem powers : Statement.{u,v} := by
  intro D θ
  refine ⟨fun χ => open_kernel D θ χ, ?_⟩
  intro Γ _ _ σ hσ
  let A := constraints D θ σ
  refine ⟨A.relIndex (latticeSaturation A),
    Nat.pos_of_ne_zero (isFiniteRelIndex_latticeSaturation A).relIndex_ne_zero, ?_⟩
  intro z hd hz a ha
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) z
  obtain ⟨f, hf, hfa⟩ := interpolate D A t
    ((constraint_test D θ σ hσ t).mpr ⟨hd, hz⟩) a ha
  let p : DualTorus D →ₜ* First D θ :=
    ⟨project D θ, QuotientGroup.continuous_mk⟩
  refine ⟨p.comp f, fun g b => ((constraint_test D θ σ hσ _).mp (hf b)).2 g,
    fun b => ((constraint_test D θ σ hσ _).mp (hf b)).1, ?_⟩
  change p (f a) ^ _ = p t ^ _
  rw [← map_pow p, hfa, map_pow p]

end Langlands.Stabilization.Local.FixedPower
