import Langlands.Endoscopy.Rigid.Global.GeometricIdeleHilbert90
import Langlands.Endoscopy.Rigid.Global.LevelFirstCohomology

/-! # Invariant representatives for adelic first hypercohomology

The permutation basis of the first torus lets us solve the coboundary
problem one orbit at a time. This leaves a single invariant point of the
second torus in each degree-one class.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution GeometricAdeles Finsupp

universe u v w

/-- Transport fixed elements for each stabilizer around the corresponding orbit. -/
theorem exists_orbit_section {G : Type u} [Group G] {S : Type v} [MulAction G S]
    {D : Type w} (B : G → S → D → D)
    (hm : ∀ g h s a, B (g * h) s a = B g (h • s) (B h s a))
    (hf : ∀ s, ∃ a, ∀ g : G, g • s = s → B g s a = a) :
    ∃ b : S → D, ∀ g s, B g s (b s) = b (g • s) := by
  choose a ha using hf
  let r (s : S) := (Quotient.mk (MulAction.orbitRel G S) s).out
  have hr (g : G) (s : S) : r (g • s) = r s :=
    congrArg Quotient.out MulAction.orbitRel.Quotient.quotient_smul_eq
  have hs (s : S) : ∃ g : G, g • r s = s :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G S) s)).symm
  choose k hk using hs
  refine ⟨fun s => B (k s) (r s) (a (r s)), fun g s => ?_⟩
  have he : ∀ x y : G, x • r s = y • r s → B x (r s) (a (r s)) = B y (r s) (a (r s)) := by
    intro x y h
    have hy : (y⁻¹ * x) • r s = r s := by rw [mul_smul, h, inv_smul_smul]
    have e := hm y (y⁻¹ * x) (r s) (a (r s))
    rwa [mul_inv_cancel_left, ha _ _ hy, hy] at e
  have e := hm g (k s) (r s) (a (r s))
  rw [hk] at e
  dsimp only
  rw [← e, hr]
  apply he
  rw [mul_smul, hk, ← hr g s, hk]

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

theorem eval_smul_single (g : Γ) (t : AdelicT ι i) (m : M ι i) :
    (g • t).eval (single (g • m) 1) = actUnits g (t.eval (single m 1)) := by
  rw [smul_T_eval]
  change actUnits g (t.eval (mapDomain (g⁻¹ • ·) (single (g • m) 1))) = _
  rw [mapDomain_single, inv_smul_smul]

theorem adelicT_ext {p q : AdelicT ι i}
    (h : ∀ m, p.eval (single m 1) = q.eval (single m 1)) : p = q := by
  let f (t : AdelicT ι i) :=
    (MonoidHom.toAdditiveRight (show Multiplicative (Y ι i) →* Āˣ from t)).toIntLinearMap
  have e : f p = f q := by
    apply lhom_ext'
    intro m
    apply LinearMap.ext_ring
    exact congrArg Additive.ofMul (h m)
  exact Points.ext fun y => congrArg Additive.toMul (LinearMap.congr_fun e y)

theorem exists_adelicT_eval (b : M ι i → Āˣ) :
    ∃ a : AdelicT ι i, ∀ m, a.eval (single m 1) = b m := by
  let f := linearCombination ℤ (fun m => Additive.ofMul (b m))
  refine ⟨AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom, fun m => ?_⟩
  change (linearCombination ℤ (fun m => Additive.ofMul (b m)) (single m 1)).toMul = _
  rw [linearCombination_single, one_smul]
  rfl

/-- Every continuous crossed homomorphism with values in the geometric adelic
points of the permutation torus is principal. -/
theorem exists_adelicT_coboundary (t : Γ → AdelicT ι i) (ht : Continuous t)
    (hc : ∀ g h, t (g * h) = t g * g • t h) :
    ∃ a, ∀ g, t g = (g • a) / a := by
  let B (g : Γ) (m : M ι i) (a : Āˣ) := actUnits g a / (t g).eval (single (g • m) 1)
  have hm (g h : Γ) (m : M ι i) (a : Āˣ) : B (g * h) m a = B g (h • m) (B h m a) := by
    unfold B
    rw [actUnits_mul, hc, mul_smul, Points.mul_eval, eval_smul_single, map_div,
      div_mul_eq_div_div_swap]
  have hf (m : M ι i) : ∃ a, ∀ g : Γ, g • m = m → B g m a = a := by
    let H := MulAction.stabilizer Γ m
    let z (g : Γ) := (t g).eval (single m 1)
    have hz (g : Γ) (hg : g ∈ H) (h : Γ) (_ : h ∈ H) :
        z (g * h) = z g * actUnits g (z h) := by
      have e := eval_smul_single g (t h) m
      rw [show g • m = m from hg] at e
      unfold z
      rw [hc, Points.mul_eval, e]
    let V : Set Γ := (i.level.subgroup : Set Γ) ∩ t ⁻¹' {1}
    have ho : IsOpen V := i.level.subgroup.isOpen.inter ((isOpen_discrete _).preimage ht)
    have hv : (1 : Γ) ∈ V := by
      refine ⟨one_mem _, show t 1 = 1 from ?_⟩
      have e := hc 1 1
      rw [one_mul, one_smul] at e
      exact (mul_eq_left.mp e.symm)
    have hV (g : Γ) (hg : g ∈ V) : g ∈ H ∧ z g = 1 := by
      constructor
      · have e := present_actY ι i g (single m 1)
        rw [actY_of_mem ι i hg.1, Module.End.one_apply, present_single, one_smul] at e
        exact e.symm
      · unfold z
        rw [show t g = 1 from hg.2, Points.one_eval]
    obtain ⟨a, ha⟩ := exists_unit_coboundary H z hz ho hv hV
    refine ⟨a, fun g hg => ?_⟩
    unfold B
    rw [hg, show (t g).eval (single m 1) = _ from ha g hg, div_div_cancel]
  obtain ⟨b, hb⟩ := exists_orbit_section B hm hf
  obtain ⟨a, ha⟩ := exists_adelicT_eval b
  refine ⟨a, fun g => eq_div_iff_mul_eq'.mpr (adelicT_ext fun m => ?_)⟩
  obtain ⟨n, rfl⟩ := MulAction.surjective g m
  rw [Points.mul_eval, eval_smul_single, ha, ha, mul_comm]
  exact (div_eq_iff_eq_mul.mp (hb g n)).symm

variable (ι i)

/-- Galois-fixed geometric adelic points of the second torus. -/
def fixedU : Subgroup (AdelicU ι i) where
  carrier := {u | ∀ g : Γ, g • u = u}
  one_mem' := fun _ => smul_one _
  mul_mem' := fun {u v} hu hv g => by rw [smul_mul', hu g, hv g]
  inv_mem' := fun {u} hu g => by rw [smul_inv', hu g]

/-- Represent a first hypercohomology class by an invariant point. -/
def ofFixedU : fixedU ι i →* adelicH ι i where
  toFun u := cls ι i ⟨(1, u.val), continuous_const, fun _ _ => by simp,
    fun g => by simpa using u.property g⟩
  map_one' := map_one (cls ι i)
  map_mul' _ _ := by
    rw [← map_mul]
    apply congrArg (cls ι i)
    apply Subtype.ext
    exact Prod.ext (one_mul (1 : Γ → AdelicT ι i)).symm rfl

theorem ofFixedU_surjective : Function.Surjective (ofFixedU ι i) := by
  intro c
  obtain ⟨x, rfl⟩ := cls_surjective ι i c
  obtain ⟨a, ha⟩ := exists_adelicT_coboundary x.val.1 x.property.1 x.property.2.1
  let y := x / boundary ι i a
  have ht : y.val.1 = 1 := funext fun g => div_eq_one.mpr (ha g)
  have hu : y.val.2 ∈ fixedU ι i := by
    intro g
    have e := y.property.2.2 g
    rw [ht, Pi.one_apply, map_one, one_mul] at e
    exact e
  refine ⟨⟨y.val.2, hu⟩, ?_⟩
  have ey : ofFixedU ι i ⟨y.val.2, hu⟩ = cls ι i y := by
    unfold ofFixedU
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    apply congrArg (cls ι i)
    apply Subtype.ext
    exact Prod.ext ht.symm rfl
  rw [ey, show y = x / boundary ι i a from rfl, map_div, (cls_eq_one _).mpr ⟨a, rfl⟩, div_one]

end Langlands.Endoscopy.Rigid.Global.LevelFirst
