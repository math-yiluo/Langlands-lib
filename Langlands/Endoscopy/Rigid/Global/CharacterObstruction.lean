import Langlands.Endoscopy.Rigid.Global.FiniteClassCriterion
import Langlands.Endoscopy.Rigid.Global.PlaceRatios

/-! # Character cocycles and the obstruction to extending an idèle-class map -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution GeometricAdeles GaloisCohomology

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A locally constant lift to the permutation lattice of a crossed homomorphism
with values in the character module. -/
structure CharacterLift where
  b : Γ → Y ι i
  lc : IsLocallyConstant b
  crossed : ∀ g h, present ι i (b (g * h)) = present ι i (b g) + g • present ι i (b h)

variable {ι i} {j : Index F}

namespace CharacterLift

variable (l : CharacterLift ι i)

/-- Boundary with values in the relation lattice. -/
def boundary (g h : Γ) : X ι i :=
  ⟨l.b g + actY ι i g (l.b h) - l.b (g * h), by
    rw [LinearMap.mem_ker, map_sub, map_add, present_actY, l.crossed, sub_self]⟩

/-- Triviality in continuous degree two after evaluation in the geometric idèle classes. -/
def Vanishes (u : fixedU ι i) : Prop :=
  ∃ a : Γ → GeometricAdeles.ClassGroup F, IsLocallyConstant a ∧
    ∀ g h, classMap u.val (.ofAdd (l.boundary g h)) = a g * actCl g (a h) / a (g * h)

theorem vanishes_of_one {u : fixedU ι i} (hu : fixedC ι i u = 1) : l.Vanishes u := by
  obtain ⟨f, he, hx⟩ := (fixedC_eq_one_iff_extension u).mp hu
  refine ⟨fun g => f (.ofAdd (l.b g)), l.lc.comp (fun y => f (.ofAdd y)), fun g h => ?_⟩
  rw [← hx]
  dsimp only [boundary]
  rw [ofAdd_sub, ofAdd_add, map_div, map_mul, he]

private theorem mul_changes {A : Type*} [CommGroup A] (a b c d e f : A) :
    a * b / c * (d * e / f) = a * d * (b * e) / (c * f) := by
  rw [div_mul_div_comm, mul_mul_mul_comm a]

theorem vanishes_of_div {u v : fixedU ι i} (hu : l.Vanishes (u / v)) (hv : l.Vanishes v) :
    l.Vanishes u := by
  obtain ⟨a, ha, ea⟩ := hu
  obtain ⟨b, hb, eb⟩ := hv
  refine ⟨fun g => a g * b g, ha.mul hb, fun g h => ?_⟩
  have e := ea g h
  rw [Subgroup.coe_div, classMap_div, eb, div_eq_iff_eq_mul] at e
  dsimp only
  rw [e, map_mul]
  exact mul_changes (a g) (actCl g (a h)) (a (g * h)) (b g) (actCl g (b h)) (b (g * h))

theorem vanishes_of_eq {u v : fixedU ι i} (he : fixedC ι i u = fixedC ι i v)
    (hv : l.Vanishes v) : l.Vanishes u :=
  l.vanishes_of_div (l.vanishes_of_one (by rw [map_div, he, div_self'])) hv

private theorem lc_actY (y : Y ι j) : IsLocallyConstant fun g : Γ => actY ι j g y := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [j.locallyConstant_quotient.eventually_eq g] with s e
  have h : g⁻¹ * s ∈ j.level.subgroup := QuotientGroup.eq.mp e.symm
  have hh := actY_of_mem ι j h
  have hh' : actY ι j s = actY ι j g := by
    calc
      _ = actY ι j (g * (g⁻¹ * s)) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, hh, mul_one]
  exact congrArg (fun f : Module.End ℤ (Y ι j) => f y) hh'

theorem vanishes_of_principal (h : i ≤ j) (v : fixedU ι j) (u : fixedU ι i)
    (hu : ∀ x : X ι i, u.val.eval x = v.val.eval (incX ι h x))
    (p : M ι j) (hp : ∀ g : Γ, inflate ι h (present ι i (l.b g)) = g • p - p) :
    l.Vanishes u := by
  obtain ⟨y, rfl⟩ := present_surjective ι j p
  let d : Γ → X ι j := fun g =>
    ⟨incY ι h (l.b g) - (actY ι j g y - y), by
      rw [LinearMap.mem_ker, map_sub, present_incY, map_sub, present_actY, hp, sub_self]⟩
  have hd : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [l.lc.eventually_eq g, (lc_actY y).eventually_eq g] with s es ey
    exact Subtype.ext (by dsimp [d] at *; rw [es, ey])
  have e (g s : Γ) : incX ι h (l.boundary g s) = d g + actX ι j g (d s) - d (g * s) := by
    apply Subtype.ext
    change incY ι h (l.b g + actY ι i g (l.b s) - l.b (g * s)) =
      (d g).val + actY ι j g (d s).val - (d (g * s)).val
    dsimp only [d]
    rw [map_sub, map_add, incY_actY, map_sub, map_sub, map_mul, Module.End.mul_apply]
    abel
  refine ⟨fun g => classMap v.val (.ofAdd (d g)), hd.comp (fun x => classMap v.val (.ofAdd x)),
    fun g s => ?_⟩
  dsimp only
  rw [classMap_apply, hu, ← classMap_apply, e, ofAdd_sub,
    ofAdd_add, map_div, map_mul, classMap_apply v.val (actX ι j g (d s)),
    fixedU_eval_action, classMap_apply v.val (d s), actCl_cl]

theorem vanishes_of_down (h : i ≤ j) (x : Coker ι j) {u : fixedU ι i}
    (hx : downC ι h x = fixedC ι i u)
    (p : M ι j) (hp : ∀ g : Γ, inflate ι h (present ι i (l.b g)) = g • p - p) :
    l.Vanishes u := by
  obtain ⟨v, rfl⟩ := ideleC_surjective ι (i := j) (E := j.field)
    (fixingSubgroup_fixedField_openNormalSubgroup j.level.subgroup).le x
  rw [downC_ideleC] at hx
  exact l.vanishes_of_eq hx.symm (l.vanishes_of_principal h (realizeU ι j j.field v)
    (realizeU ι i j.field (restrictIdeles ι j.field h v)) (fun _ => rfl) p hp)

end CharacterLift

/-- Detection by evaluation of the connecting homomorphism on character cocycles. -/
def CharacterObstructionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (u : fixedU ι i), (∀ l : CharacterLift ι i, l.Vanishes u) → fixedC ι i u = 1

theorem cokernelDetection_of_obstruction (hd : CharacterObstructionStatement.{u}) :
    CokernelDetectionStatement.{u} := by
  intro F _ _ ι i x hx
  obtain ⟨u, rfl⟩ := fixedC_surjective ι i x
  obtain ⟨l, hl⟩ := not_forall.mp (mt (hd F ι i u) hx)
  refine ⟨fun g => present ι i (l.b g), (l.lc.comp (present ι i)).continuous, l.crossed, ?_⟩
  rintro j h y hy ⟨p, hp⟩
  exact hl (l.vanishes_of_down h y hy p hp)

end Langlands.Endoscopy.Rigid.Global.LevelFirst
