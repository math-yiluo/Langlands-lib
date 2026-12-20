import Langlands.Endoscopy.Weighted.PlacedFixedCenter
import Langlands.Endoscopy.Weighted.RealDualTorusProof
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof
import Mathlib.RingTheory.Flat.Localization

/-! # Character equations for a placed fixed centre -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Multiplicative FixedCenterCharacters Submodule

section Lattice

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A character kills an integral span exactly when it kills the spanning set. -/
theorem mem_latticeAnnihilator_span (G : Set X) (χ : TorusPoints X) :
    χ ∈ latticeAnnihilator (span ℤ G).toAddSubgroup ↔ ∀ x ∈ G, χ (ofAdd x) = 1 := by
  constructor
  · intro h x hx
    have hx' : x ∈ span ℤ G := subset_span hx
    exact h (ofAdd x) hx'
  · intro h y hy
    have hx : y.toAdd ∈ span ℤ G := hy
    change χ (ofAdd y.toAdd) = 1
    generalize y.toAdd = x at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [ofAdd_zero, map_one]
    | add x z _ _ hx hz => rw [ofAdd_add, map_mul, hx, hz, one_mul]
    | smul a x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]

/-- Saturation commutes with inverse images. -/
theorem latticeSaturation_comap (f : X →+ Y) (A : AddSubgroup Y) :
    latticeSaturation (A.comap f) = (latticeSaturation A).comap f := by
  ext x
  constructor
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul]
    exact hx
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    change f (n • x) ∈ A
    rw [map_nsmul]
    exact hx

/-- Precomposition with a surjection has image the characters killing its kernel. -/
theorem range_eq_latticeAnnihilator_ker (r : X →+ Y) (hr : Function.Surjective r)
    (e : TorusPoints Y →* TorusPoints X) (he : ∀ a x, e a (ofAdd x) = a (ofAdd (r x))) :
    e.range = latticeAnnihilator r.ker := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩ x hx
    have h0 : r x.toAdd = 0 := hx
    rw [← ofAdd_toAdd x, he, h0, ofAdd_zero, map_one]
  · intro χ hχ
    have hker : r.ker ≤ χ.toAdditiveRight.ker := by
      intro x hx
      exact congrArg Additive.ofMul (hχ (ofAdd x) hx)
    let η := r.liftOfSurjective hr ⟨χ.toAdditiveRight, hker⟩
    have hη (x : X) : η (r x) = χ.toAdditiveRight x :=
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    refine ⟨η.toMultiplicativeLeft, MonoidHom.ext fun x => ?_⟩
    rw [← ofAdd_toAdd x, he]
    exact congrArg Additive.toMul (hη x.toAdd)

end Lattice

section Centres

variable {Γ : Type*} [Group Γ]

/-- The dual centre is the annihilator of the integral coroot lattice. -/
theorem dualCentre_eq_latticeAnnihilator (E : BasedDatum) :
    dualCentre E = latticeAnnihilator (E.datum.corootSpan ℤ).toAddSubgroup := by
  ext κ
  refine (mem_dualCentre E κ).trans (Iff.trans ?_ (mem_latticeAnnihilator_span _ κ).symm)
  exact ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩

/-- A point is fixed by an automorphism exactly when it kills the differences
`y - a⁻¹ y`. -/
theorem dualAction_eq_self_iff (E : BasedDatum) (a : E.datum.Aut) (κ : DualTorus E) :
    dualAction E a κ = κ ↔ ∀ y, κ (ofAdd (y - a.coweightEquiv.symm y)) = 1 := by
  constructor
  · intro h y
    have h' : κ (ofAdd (a.coweightEquiv.symm y)) = κ (ofAdd y) := by
      conv_lhs => rw [← h]
      rw [dualAction_apply, LinearEquiv.apply_symm_apply]
    rw [ofAdd_sub, map_div, h', div_self']
  · intro h
    refine MonoidHom.ext fun x => ?_
    change dualAction E a κ (ofAdd x.toAdd) = κ (ofAdd x.toAdd)
    have hx := h (a.coweightEquiv x.toAdd)
    rw [LinearEquiv.symm_apply_apply, ofAdd_sub, map_div, div_eq_one] at hx
    rw [dualAction_apply]
    exact hx

/-- The pinned fixed centre is the annihilator of the coroots and the action
differences. -/
theorem pinnedFixedCentre_eq_latticeAnnihilator (E : BasedDatum.{0,0,0})
    (s : Γ →* basedAutomorphisms E.datum E.base) :
    LocalDuality.pinnedFixedCentre E s = latticeAnnihilator
      (span ℤ {z | ∃ (γ : Γ) (y : E.Y), z = y - (s γ).val.coweightEquiv.symm y} ⊔
        E.datum.corootSpan ℤ).toAddSubgroup := by
  have hspan : span ℤ {z | ∃ (γ : Γ) (y : E.Y), z = y - (s γ).val.coweightEquiv.symm y} ⊔
      E.datum.corootSpan ℤ = span ℤ ({z | ∃ (γ : Γ) (y : E.Y),
        z = y - (s γ).val.coweightEquiv.symm y} ∪ Set.range E.datum.coroot) :=
    (span_union _ _).symm
  ext κ
  rw [hspan, mem_latticeAnnihilator_span]
  constructor
  · rintro ⟨hc, hf⟩ x (⟨γ, y, rfl⟩ | ⟨i, rfl⟩)
    · exact (dualAction_eq_self_iff E (s γ).val κ).mp (hf γ) y
    · exact (mem_dualCentre E κ).mp hc i
  · intro h
    exact ⟨(mem_dualCentre E κ).mpr fun i => h _ (Or.inr ⟨i, rfl⟩),
      fun γ => (dualAction_eq_self_iff E (s γ).val κ).mpr fun y => h _ (Or.inl ⟨γ, y, rfl⟩)⟩

end Centres

namespace FixedCenterCharacters

variable {Γ : Type*} [Group Γ] (E : BasedDatum) (t : Γ →* E.datum.Aut)

/-- The integral relations: the coroots and the integral action differences. -/
private abbrev integralRelations : Submodule ℤ E.Y :=
  span ℤ ({z | ∃ (γ : Γ) (y : E.Y), z = y - (t γ).coweightEquiv.symm y} ∪
    Set.range E.datum.coroot)

/-- Rational vectors with a positive integral multiple coming from `N`. -/
private def denominators (N : Submodule ℤ E.Y) : Submodule ℚ E.YQ where
  carrier := {z | ∃ n : ℕ, 0 < n ∧ ∃ m ∈ N, ratMap E.Y m = (n : ℚ) • z}
  zero_mem' := ⟨1, Nat.one_pos, 0, N.zero_mem, by rw [map_zero, smul_zero]⟩
  add_mem' := by
    rintro x y ⟨m, hm, a, ha, hx⟩ ⟨n, hn, b, hb, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, n • a + m • b,
      N.add_mem (nsmul_mem ha n) (nsmul_mem hb m), ?_⟩
    rw [map_add, map_nsmul, map_nsmul, hx, hy, ← Nat.cast_smul_eq_nsmul ℚ n,
      ← Nat.cast_smul_eq_nsmul ℚ m, smul_smul, smul_smul, Nat.cast_mul, smul_add,
      mul_comm (n : ℚ) (m : ℚ)]
  smul_mem' := by
    rintro c z ⟨n, hn, m, hm, hz⟩
    refine ⟨c.den * n, Nat.mul_pos c.den_pos hn, c.num • m, zsmul_mem hm c.num, ?_⟩
    rw [map_zsmul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, Nat.cast_mul,
      mul_right_comm, Rat.den_mul_eq_num]

/-- Every rational relation has a positive integral multiple among the
integral relations. -/
private theorem relations_le :
    relations E t ≤ denominators E (integralRelations E t) := by
  apply sup_le
  · rw [span_le]
    rintro _ ⟨γ, y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul c x =>
      have hx : (1 : ℚ) ⊗ₜ[ℤ] (x - (t γ).coweightEquiv.symm x) ∈
          denominators E (integralRelations E t) :=
        ⟨1, Nat.one_pos, _, subset_span (Or.inl ⟨γ, x, rfl⟩), by rw [Nat.cast_one, one_smul]; rfl⟩
      have h := (denominators E (integralRelations E t)).smul_mem c hx
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_sub] at h
      rw [LinearEquiv.baseChange_tmul]
      exact h
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, add_sub_add_comm]
      exact add_mem h₁ h₂
  · rw [span_le]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨1, Nat.one_pos, E.datum.coroot i, subset_span (Or.inr ⟨i, rfl⟩),
      by rw [Nat.cast_one, one_smul]; rfl⟩

/-- The integral relations map to zero in the rational quotient. -/
private theorem integralRelations_le_ker :
    integralRelations E t ≤ LinearMap.ker (project E t) := by
  rw [span_le]
  rintro _ (⟨γ, x, rfl⟩ | ⟨i, rfl⟩)
  · apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply mem_sup_left
    apply subset_span
    refine ⟨γ, ratMap E.Y x, ?_⟩
    rw [map_sub]
    rfl
  · apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact mem_sup_right (subset_span ⟨i, Set.mem_univ i, rfl⟩)

/-- The kernel of the integral projection is the saturation of the integral
relations: clear denominators in a rational relation. -/
theorem project_eq_zero_iff (y : E.Y) :
    project E t y = 0 ↔ y ∈ latticeSaturation (span ℤ ({z | ∃ (γ : Γ) (y : E.Y),
      z = y - (t γ).coweightEquiv.symm y} ∪ Set.range E.datum.coroot)).toAddSubgroup := by
  constructor
  · intro h
    have hr : ratMap E.Y y ∈ relations E t := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨n, hn, m, hm, he⟩ := relations_le E t hr
    have hm' : m = n • y := by
      apply Module.Flat.tensorProduct_mk_injective ℤ E.Y ℚ
      change ratMap E.Y m = ratMap E.Y (n • y)
      rw [he, map_nsmul, Nat.cast_smul_eq_nsmul]
    exact ⟨n, hn, hm' ▸ hm⟩
  · rintro ⟨n, hn, hy⟩
    have h : project E t (n • y) = 0 := integralRelations_le_ker E t hy
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end FixedCenterCharacters

/-- The placed centre and fixed centre are the annihilators of the integral
equations; restriction to the connected character lattice is onto with kernel the
saturated equations, and evaluation identifies its characters with the identity
component of the placed fixed centre. -/
theorem placedFixedCenter {D E : BasedDatum.{0,0,0}} {Γ : Type*} [Group Γ]
    (i : DualTorusPlacement D E) (s : Γ →* basedAutomorphisms E.datum E.base) :
    PlacedFixedCenterStatement i s := by
  let t := (basedAutomorphisms E.datum E.base).subtype.comp s
  have hsurj : Function.Surjective (i.fixedRestriction s) :=
    (LinearMap.surjective_rangeRestrict (project E t)).comp i.onto
  have h1 : i.center = latticeAnnihilator ((E.datum.corootSpan ℤ).toAddSubgroup.comap
      i.characters) := by
    change (dualCentre E).map (dualProjection i.characters) = _
    rw [dualCentre_eq_latticeAnnihilator]
    exact map_latticeAnnihilator E D i.characters _
  have h2 : i.fixedCenter s = latticeAnnihilator (i.fixedEquations s) := by
    change (LocalDuality.pinnedFixedCentre E s).map (dualProjection i.characters) = _
    rw [pinnedFixedCentre_eq_latticeAnnihilator]
    exact map_latticeAnnihilator E D i.characters _
  have h3 : latticeSaturation (i.fixedEquations s) = (i.fixedRestriction s).ker := by
    have hspan : span ℤ {z | ∃ (γ : Γ) (y : E.Y), z = y - (s γ).val.coweightEquiv.symm y} ⊔
        E.datum.corootSpan ℤ = span ℤ ({z | ∃ (γ : Γ) (y : E.Y),
          z = y - (t γ).coweightEquiv.symm y} ∪ Set.range E.datum.coroot) :=
      (span_union _ _).symm
    ext x
    rw [DualTorusPlacement.fixedEquations, hspan, latticeSaturation_comap, AddSubgroup.mem_comap,
      AddMonoidHom.mem_ker, ← project_eq_zero_iff E t]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨h1, h2, h3, hsurj, ?_, ?_⟩
  · intro a b h
    refine MonoidHom.ext fun x => ?_
    obtain ⟨y, hy⟩ := hsurj x.toAdd
    have hab := DFunLike.congr_fun h (ofAdd y)
    change a (ofAdd (i.fixedRestriction s y)) = b (ofAdd (i.fixedRestriction s y)) at hab
    rw [hy, ofAdd_toAdd] at hab
    exact hab
  · rw [h2, dualNeutral_latticeAnnihilator, h3]
    exact range_eq_latticeAnnihilator_ker (i.fixedRestriction s) hsurj (i.fixedEvaluation s)
      fun _ _ => rfl

end Langlands.Endoscopy.Weighted
