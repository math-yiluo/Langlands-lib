import Langlands.Endoscopy.Rigid.Global.PermutationAdelicHilbert90
import Langlands.Endoscopy.Rigid.Global.LevelFirstCokernel
import Langlands.Endoscopy.Rigid.Global.ResolutionLift

/-! # A geometric idèle-class criterion for the global image

A fixed adelic point in the second torus represents a global class precisely
when its map on the relation lattice extends equivariantly to the permutation
lattice after passing to geometric idèle classes.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution GeometricAdeles

universe u v

variable {F : Type u} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "Ā" => GeometricAdeles F

namespace GeometricAdeles

theorem principal_injective : Function.Injective (principal (F := F)) := by
  intro a b h
  apply Units.ext
  exact Algebra.TensorProduct.includeLeft_injective (R := F) (S := F) (A := K)
    (B := Langlands.Global.Adeles F)
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)
    (congrArg Units.val h)

/-- Geometric adelic units modulo principal units. -/
abbrev ClassGroup (F : Type u) [Field F] [NumberField F] :=
  (GeometricAdeles F)ˣ ⧸ (principal (F := F)).range

/-- Projection to geometric idèle classes. -/
def cl : Āˣ →* ClassGroup F := QuotientGroup.mk' _

theorem cl_eq_one (x : Āˣ) : cl x = 1 ↔ ∃ a, principal a = x :=
  QuotientGroup.eq_one_iff _

/-- The action on geometric idèle classes. -/
def actCl (g : Γ) : ClassGroup F →* ClassGroup F :=
  QuotientGroup.map _ _ (actUnits g) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨g • a, principal_smul g a⟩)

theorem actCl_cl (g : Γ) (a : Āˣ) : actCl g (cl a) = cl (actUnits g a) := rfl

end GeometricAdeles

namespace LevelFirst

variable {L : Type v} [AddCommGroup L]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

/-- Apply the principal map to the values of a torus point. -/
def principalPoint : Points L K →* Points L Ā where
  toFun p := principal.comp (show Multiplicative L →* Kˣ from p)
  map_one' := Points.ext fun _ => map_one principal
  map_mul' _ _ := Points.ext fun _ => map_mul principal _ _

theorem principalPoint_eval (p : Points L K) (x : L) :
    (principalPoint p).eval x = principal (p.eval x) := rfl

theorem principalPoint_injective : Function.Injective (principalPoint (F := F) (L := L)) := by
  intro p q e
  apply Points.ext
  intro x
  exact principal_injective (congrArg (fun a : Points L Ā => a.eval x) e)

theorem principalPoint_iff (p : Points L Ā) :
    (∃ q, principalPoint q = p) ↔ ∀ x, cl (p.eval x) = 1 := by
  constructor
  · rintro ⟨q, rfl⟩ x
    exact (cl_eq_one _).mpr ⟨q.eval x, rfl⟩
  · intro h
    choose b hb using fun x => (cl_eq_one _).mp (h x)
    let q : Multiplicative L →* Kˣ := {
      toFun := fun x => b x.toAdd
      map_one' := principal_injective (by
        change principal (b 0) = principal 1
        rw [hb, Points.eval_zero, map_one])
      map_mul' := fun x y => principal_injective (by
        change principal (b (x.toAdd + y.toAdd)) = principal (b x.toAdd * b y.toAdd)
        rw [hb, Points.eval_add, map_mul, hb, hb]) }
    exact ⟨q, Points.ext hb⟩

theorem principalEmbed_injective : Function.Injective (principalEmbed ι i) := by
  intro p q e
  apply embed_injective ι i K
  apply principalPoint_injective
  exact e

theorem principalEmbed_iff (t : AdelicT ι i) (ht : isogeny ι i Ā t = 1) :
    (∃ p, principalEmbed ι i p = t) ↔ ∀ y, cl (t.eval y) = 1 := by
  rw [← principalPoint_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨embed ι i K p, rfl⟩
  · rintro ⟨q, rfl⟩
    have hq : isogeny ι i K q = 1 := by
      apply principalPoint_injective
      rw [map_one]
      exact ht
    obtain ⟨p, rfl⟩ := (isogeny_eq_one_iff ι i K q).mp hq
    exact ⟨p, rfl⟩

variable (ι i) in
/-- Project the class represented by an invariant point to the cokernel. -/
def fixedC : fixedU ι i →* Coker ι i := (projC ι i).comp (ofFixedU ι i)

theorem fixedC_surjective (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) :
    Function.Surjective (fixedC ι i) :=
  (projC_surjective ι i).comp (ofFixedU_surjective ι i)

private theorem exists_globalZ (a : AdelicT ι i)
    (h : ∀ g : Γ, ∃ p, principalEmbed ι i p = (g • a) / a) :
    ∃ z : globalZ ι i, ∀ g, principalEmbed ι i (z.val g) = (g • a) / a := by
  choose z hz using h
  have hc : Continuous z := by
    obtain ⟨r, hr⟩ := (principalEmbed_injective (ι := ι) (i := i)).hasLeftInverse
    have e : z = r ∘ (fun g : Γ => (g • a) / a) := funext fun g => by
      change z g = r ((g • a) / a)
      rw [← hz, hr (z g)]
    rw [e]
    exact (show Continuous r from continuous_of_discreteTopology).comp
      ((continuous_id.smul continuous_const).div' continuous_const)
  have hm (g h : Γ) : z (g * h) = z g * g • z h := by
    apply principalEmbed_injective
    rw [map_mul, principalEmbed_smul, hz, hz, hz, smul_div', mul_smul,
      mul_comm, div_mul_div_cancel]
  exact ⟨⟨z, hc, hm⟩, hz⟩

/-- A lift of the invariant point gives a global representative exactly when
its Galois differences are principal on all characters. -/
theorem fixedC_eq_one_iff_lift (u : fixedU ι i) :
    fixedC ι i u = 1 ↔ ∃ a : AdelicT ι i, isogeny ι i Ā a = u.val ∧
      ∀ (g : Γ) y, cl (((g • a) / a).eval y) = 1 := by
  let x : adelicZ ι i := ⟨(1, u.val), continuous_const, fun _ _ => by simp,
    fun g => by simpa using u.property g⟩
  change projC ι i (cls ι i x) = 1 ↔ _
  rw [projC_eq_one]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := (cls_eq x (embedZ ι i z)).mp hz.symm
    refine ⟨a, ?_, fun g => ?_⟩
    · have e := congrArg (fun w : adelicZ ι i => w.val.2) ha
      change isogeny ι i Ā a = u.val / 1 at e
      rwa [div_one] at e
    · have e := congrArg (fun w : adelicZ ι i => w.val.1 g) ha
      change (g • a) / a = 1 / principalEmbed ι i (z.val g) at e
      rw [e, one_div, ← map_inv]
      exact (principalPoint_iff _).mp ⟨embed ι i K (z.val g)⁻¹, rfl⟩
  · rintro ⟨a, ha, h⟩
    have hp (g : Γ) : ∃ p, principalEmbed ι i p = (g • a) / a := by
      apply (principalEmbed_iff _ _).mpr (h g)
      rw [map_div, isogeny_smul, ha, u.property g, div_self']
    obtain ⟨z, hz⟩ := exists_globalZ a hp
    refine ⟨z⁻¹, Eq.symm ((cls_eq x (embedZ ι i z⁻¹)).mpr ⟨a, ?_⟩)⟩
    apply Subtype.ext
    apply Prod.ext
    · funext g
      change (g • a) / a = 1 / principalEmbed ι i (z.val g)⁻¹
      rw [map_inv, one_div, inv_inv, hz]
    · change isogeny ι i Ā a = u.val / 1
      rw [div_one, ha]

/-- The map on the lattice obtained by projecting the values of a point
to geometric idèle classes. -/
def classMap (p : Points L Ā) : Multiplicative L →* GeometricAdeles.ClassGroup F :=
  cl.comp (show Multiplicative L →* Āˣ from p)

theorem classMap_apply (p : Points L Ā) (y : L) :
    classMap p (.ofAdd y) = cl (p.eval y) := rfl

theorem classMap_div (p q : Points L Ā) (y : L) :
    classMap (p / q) (.ofAdd y) = classMap p (.ofAdd y) / classMap q (.ofAdd y) :=
  map_div cl (p.eval y) (q.eval y)

theorem permHom_ext {D : Type v} [CommGroup D] {f h : Multiplicative (Y ι i) →* D}
    (e : ∀ m, f (.ofAdd (Finsupp.single m 1)) = h (.ofAdd (Finsupp.single m 1))) : f = h := by
  let l (w : Multiplicative (Y ι i) →* D) : Y ι i →ₗ[ℤ] Additive D :=
    (MonoidHom.toAdditiveRight w).toIntLinearMap
  have he : l f = l h := by
    apply Finsupp.lhom_ext'
    intro m
    apply LinearMap.ext_ring
    exact congrArg Additive.ofMul (e m)
  exact MonoidHom.ext fun y => congrArg Additive.toMul (LinearMap.congr_fun he y.toAdd)

theorem classMap_surjective :
    Function.Surjective (classMap (F := F) (L := Y ι i)) := by
  intro f
  choose b hb using fun m : M ι i =>
    (show Function.Surjective (cl (F := F)) from QuotientGroup.mk'_surjective _)
      (f (.ofAdd (Finsupp.single m 1)))
  obtain ⟨a, ha⟩ := exists_adelicT_eval b
  refine ⟨a, ?_⟩
  apply permHom_ext (ι := ι) (i := i) (D := GeometricAdeles.ClassGroup F)
  intro m
  exact (congrArg cl (ha m)).trans (hb m)

theorem classMap_equivariant_iff (a : AdelicT ι i) :
    (∀ (g : Γ) y, cl (((g • a) / a).eval y) = 1) ↔
    ∀ (g : Γ) y, classMap a (.ofAdd (actY ι i g y)) = actCl g (classMap a (.ofAdd y)) := by
  have e (g : Γ) (y : Y ι i) :
      cl (((g • a) / a).eval y) = 1 ↔
      cl (a.eval y) = actCl g (cl (a.eval (actY ι i g⁻¹ y))) := by
    rw [← classMap_apply, classMap_div, div_eq_one, classMap_apply, classMap_apply,
      smul_T_eval, actCl_cl, eq_comm]
  constructor
  · intro h g y
    have he := (e g _).mp (h g (actY ι i g y))
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at he
  · intro h g y
    apply (e g y).mpr
    have he := h g (actY ι i g⁻¹ y)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at he

/-- Vanishing in the cokernel is equivalent to equivariant extendibility of
the geometric idèle-class map from the relation lattice. -/
theorem fixedC_eq_one_iff_extension (u : fixedU ι i) :
    fixedC ι i u = 1 ↔
      ∃ f : Multiplicative (Y ι i) →* GeometricAdeles.ClassGroup F,
        (∀ (g : Γ) y, f (.ofAdd (actY ι i g y)) = actCl g (f (.ofAdd y))) ∧
        ∀ x : X ι i, f (.ofAdd x.val) = classMap u.val (.ofAdd x) := by
  rw [fixedC_eq_one_iff_lift]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨classMap a, (classMap_equivariant_iff _).mp he, fun x => ?_⟩
    rw [← ha]
    rfl
  · rintro ⟨f, he, hx⟩
    obtain ⟨a, rfl⟩ := classMap_surjective f
    have hp : ∃ q, principalPoint q = isogeny ι i Ā a / u.val := by
      apply (principalPoint_iff _).mpr
      intro x
      rw [← classMap_apply, classMap_div, div_eq_one]
      exact hx x
    obtain ⟨q, hq⟩ := hp
    obtain ⟨b, rfl⟩ := isogeny_surjective K q
    have hb : isogeny ι i Ā (principalPoint b) = isogeny ι i Ā a / u.val := hq
    refine ⟨a / principalPoint b, by rw [map_div, hb, div_div_cancel], ?_⟩
    apply (classMap_equivariant_iff _).mpr
    have ec : classMap (a / principalPoint b) = classMap a := by
      apply MonoidHom.ext
      intro y
      change classMap (a / principalPoint b) (.ofAdd y.toAdd) = classMap a (.ofAdd y.toAdd)
      rw [classMap_div, classMap_apply (principalPoint b),
        (principalPoint_iff _).mp ⟨b, rfl⟩, div_one]
    rw [ec]
    exact he

end LevelFirst
end Langlands.Endoscopy.Rigid.Global
