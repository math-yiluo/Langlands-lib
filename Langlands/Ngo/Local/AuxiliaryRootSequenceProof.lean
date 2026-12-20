import Langlands.Ngo.Local.AuxiliaryRootSequence
import Langlands.Ngo.Local.AuxiliaryCameralCoverProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Character restriction and descent in the auxiliary sequence -/

noncomputable section
open CategoryTheory Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v

namespace AuxiliaryRoot

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

section Descent

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (A : CommAlgCat.{u} (CommRingCat.of R))

local notation "ι" => (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A))

private theorem trace_descent [Fintype W] (hi : Function.Injective (algebraMap R B))
    (hf : ∀ b, (∀ w, ρ w b = b) → ∃ r, algebraMap R B r = b)
    (hu : IsUnit (Fintype.card W : R)) :
    Function.Injective ι ∧
    ∀ b, (∀ w, FixedWeil.act ρ A w b = b) → ∃ a, ι a = b := by
  classical
  let S : B →ₗ[R] B := ∑ w, (ρ w).toLinearMap
  have hS (b : B) : S b = ∑ w, ρ w b := by simp [S]
  have h (b : B) : ∃ r, algebraMap R B r = S b := by
    apply hf
    intro v
    rw [hS, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w => by
      change ρ v (ρ w b) = ρ (v * w) b
      rw [map_mul]
      rfl
  choose t ht using h
  let tr : B →ₗ[R] R := {
    toFun := t
    map_add' := fun x y => hi (by rw [ht, map_add, map_add, ht, ht])
    map_smul' := fun r x => hi (by
      change algebraMap R B (t (r • x)) = algebraMap R B (r * t x)
      rw [ht, map_mul, ht, map_smul, Algebra.smul_def]) }
  let T := (TensorProduct.lid R A).toLinearMap.comp (tr.rTensor A)
  have Tpure (b : B) (a : A) : T (b ⊗ₜ[R] a) = t b • a := by simp [T, tr]
  have hT (z : B ⊗[R] A) : ι (T z) = ∑ w, FixedWeil.act ρ A w z := by
    induction z using TensorProduct.inductionOn with
    | tmul b a =>
      rw [Tpure, map_smul]
      change t b • ((1 : B) ⊗ₜ[R] a) = ∑ w, ρ w b ⊗ₜ[R] a
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one, ht, hS,
        TensorProduct.sum_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
  have ht1 : t 1 = (Fintype.card W : R) := hi (by simp [ht, hS])
  obtain ⟨u, hu⟩ := hu
  constructor
  · intro a b hab
    have e := congrArg T hab
    change T ((1 : B) ⊗ₜ[R] a) = T ((1 : B) ⊗ₜ[R] b) at e
    rw [Tpure, Tpure, ht1, ← hu] at e
    exact (MulAction.injective u) e
  · intro b hb
    refine ⟨(↑u⁻¹ : R) • T b, ?_⟩
    rw [map_smul, hT]
    simp only [hb, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      ← hu, smul_smul, Units.inv_mul, one_smul]

private theorem units_descent
    (h : Function.Injective ι ∧
      ∀ b, (∀ w, FixedWeil.act ρ A w b = b) → ∃ a, ι a = b)
    (b : (B ⊗[R] A)ˣ) (hb : ∀ w, Units.map (FixedWeil.act ρ A w).toMonoidHom b = b) :
    ∃ a : Aˣ, Units.map (ι).toMonoidHom a = b := by
  obtain ⟨a, ha⟩ := h.2 b.val (fun w => congrArg Units.val (hb w))
  obtain ⟨c, hc⟩ := h.2 (b⁻¹).val (fun w =>
    congrArg Units.val (show Units.map (FixedWeil.act ρ A w).toMonoidHom b⁻¹ = b⁻¹ by
      rw [map_inv, hb]))
  exact ⟨⟨a, c, h.1 (by rw [map_mul, ha, hc, map_one, Units.mul_inv]),
    h.1 (by rw [map_mul, hc, ha, map_one, Units.inv_mul])⟩, Units.ext ha⟩

end Descent

private theorem on_sum {U V : Type u} [CommRing U] [CommRing V]
    (f g : U →+* V) {x y : U} (hx : f x = g x) (hy : f y = g y) :
    f (x + y) = g (x + y) := by rw [map_add, map_add, hx, hy]

variable {K : Type u} [Field K] (D : BasedDatum.{v,u,u}) (hg : GoodCharacteristic K D.base)
  (A : Test K D.datum)

local notation "F" => auxiliaryTest K D
local notation "ρ" => toralInvariantAction K D.datum
local notation "ρ₁" => toralInvariantAction K (datum D)
local notation "ι" => (Algebra.TensorProduct.includeRight (R := toralInvariants K D.datum)
  (A := toralAlgebra K D.X) (B := A))

def cover : coverRing K (datum D) ((F).obj A) ≃+* coverRing K D.datum A :=
  (auxiliaryCover_exists K D hg A).choose

theorem cover_tmul (f : toralAlgebra K (X D)) (z : (F).obj A) :
    cover D hg A (f ⊗ₜ[toralInvariants K (datum D)] z) =
      auxiliaryRestriction K D f ⊗ₜ[toralInvariants K D.datum] (show A from z) :=
  (auxiliaryCover_exists K D hg A).choose_spec f z

theorem cover_act (w : D.datum.weylGroup) (z : coverRing K (datum D) ((F).obj A)) :
    cover D hg A (FixedWeil.act ρ₁ ((F).obj A) (weylEquiv D w) z) =
      FixedWeil.act ρ A w (cover D hg A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f a =>
    change cover D hg A (toralAction K (datum D) (weylEquiv D w) f ⊗ₜ[_] a) = _
    rw [cover_tmul, cover_tmul]
    exact congrArg (fun g => g ⊗ₜ[toralInvariants K D.datum] (show A from a))
      (DFunLike.congr_fun (auxiliaryRestriction_action K D w) f)
  | add x y hx hy =>
    exact on_sum ((cover D hg A).toRingHom.comp
      (FixedWeil.act ρ₁ ((F).obj A) (weylEquiv D w)).toRingHom)
      ((FixedWeil.act ρ A w).toRingHom.comp (cover D hg A).toRingHom)
      (x := x) (y := y) hx hy

variable {A} {A' : Test K D.datum}

theorem cover_natural (f : A ⟶ A') (z : coverRing K (datum D) ((F).obj A)) :
    cover D hg A' (coverMap ((F).map f) z) = coverMap f (cover D hg A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    change cover D hg A' (b ⊗ₜ[_] ((F).map f) a) = _
    rw [cover_tmul, cover_tmul]
    rfl
  | add x y hx hy =>
    exact on_sum ((cover D hg A').toRingHom.comp (coverMap ((F).map f)))
      ((coverMap f).comp (cover D hg A).toRingHom) (x := x) (y := y) hx hy

variable (A)

local notation "J" => rootPoints K D.datum A
local notation "J₁" => rootPoints K (datum D) (Functor.obj (auxiliaryTest K D) A)

def value (b : J₁) : Multiplicative (X D) →* (coverRing K D.datum A)ˣ :=
  (Units.map (cover D hg A).toMonoidHom).comp b.val.val

theorem value_injective : Function.Injective (value D hg A) := by
  intro b c h
  apply Subtype.ext
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  exact Units.map_injective (f := (cover D hg A).toMonoidHom)
    (cover D hg A).injective (DFunLike.congr_fun h x)

theorem value_act (b : J₁) (w : D.datum.weylGroup) (x : X D) :
    value D hg A b (ofAdd (weylEquiv D w • x)) =
      Units.map (FixedWeil.act ρ A w).toMonoidHom (value D hg A b (ofAdd x)) := by
  have he := b.val.property (weylEquiv D w) x
  apply Units.ext
  exact (congrArg (fun u => cover D hg A (Units.val u)) he).trans (cover_act D hg A w _)

theorem value_root (b : J₁) {L : Type u} [Field L] [IsAlgClosed L]
    (r : coverRing K D.datum A →+* L) (i : D.I) (hr : ReflectionFixed r i) :
    r (value D hg A b (ofAdd (root D i)) : coverRing K D.datum A) = 1 := by
  apply b.property L (r.comp (cover D hg A).toRingHom) i
  intro t
  change r (cover D hg A (FixedWeil.act ρ₁ _ _ t)) = _
  rw [← weylEquiv_ofIdx, cover_act]
  exact hr _

set_option maxHeartbeats 1500000 in
theorem value_exists (a : Multiplicative (X D) →* (coverRing K D.datum A)ˣ)
    (ha : ∀ (w : D.datum.weylGroup) (x : X D), a (ofAdd (weylEquiv D w • x)) =
      Units.map (FixedWeil.act ρ A w).toMonoidHom (a (ofAdd x)))
    (hr : ∀ (L : Type u) [Field L] [IsAlgClosed L] (r : coverRing K D.datum A →+* L)
      (i : D.I), ReflectionFixed r i → r (a (ofAdd (root D i)) : coverRing K D.datum A) = 1) :
    ∃ b : J₁, value D hg A b = a := by
  let b := (Units.map (cover D hg A).symm.toMonoidHom).comp a
  have he (x) : cover D hg A (b x : coverRing K (datum D) ((F).obj A)) = (a x).val :=
    (cover D hg A).apply_symm_apply _
  have hb : b ∈ fixedPoints K (datum D) ((F).obj A) := by
    intro v x
    obtain ⟨w, hw⟩ := (weylEquiv D).surjective v
    subst v
    apply Units.ext
    apply (cover D hg A).injective
    refine (he (ofAdd (weylEquiv D w • x))).trans ?_
    exact (congrArg Units.val (ha w x)).trans
      ((congrArg (FixedWeil.act ρ A w) (he (ofAdd x)).symm).trans (cover_act D hg A w _).symm)
  refine ⟨⟨⟨b, hb⟩, ?_⟩, MonoidHom.ext fun x => Units.ext (he x)⟩
  intro L _ _ r i hi
  change r ((cover D hg A).symm (a (ofAdd (root D i))).val) = 1
  refine hr L (r.comp (cover D hg A).symm.toRingHom) i ?_
  intro t
  obtain ⟨t, rfl⟩ := (cover D hg A).surjective t
  change r ((cover D hg A).symm (FixedWeil.act ρ A _ (cover D hg A t))) =
    r ((cover D hg A).symm (cover D hg A t))
  rw [← cover_act, weylEquiv_ofIdx, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  exact hi t

section Lift

variable {U V Z : Type*} [Group U] [Group V] [Group Z] (f : U →* Z) (g : V →* Z)
  (hi : Function.Injective g) (h : ∀ u, ∃ v, g v = f u)

private def lift : U →* V where
  toFun u := (h u).choose
  map_one' := hi ((h 1).choose_spec.trans ((map_one f).trans (map_one g).symm))
  map_mul' x y := hi (by rw [map_mul g, (h x).choose_spec, (h y).choose_spec,
    (h (x * y)).choose_spec, map_mul])

end Lift

private abbrev charGroupAux (U V : Type u) [AddCommGroup U] [CommRing V] :
    CommGroup (Multiplicative U →* Vˣ) := inferInstance

local instance charGroup :
    CommGroup (Multiplicative (X D) →* (coverRing K D.datum A)ˣ) :=
  charGroupAux (X D) (coverRing K D.datum A)

def valueHom : J₁ →* (Multiplicative (X D) →* (coverRing K D.datum A)ˣ) where
  toFun := value D hg A
  map_one' := MonoidHom.ext fun _ => map_one (Units.map (cover D hg A).toMonoidHom)
  map_mul' a b := MonoidHom.ext fun x =>
    map_mul (Units.map (cover D hg A).toMonoidHom) (a.val.val x) (b.val.val x)

def includeValue : J →* (Multiplicative (X D) →* (coverRing K D.datum A)ˣ) where
  toFun a := a.val.val.comp (Endoscopy.ConnectedCentreDatum.restrict D).toAddMonoidHom.toMultiplicative
  map_one' := MonoidHom.ext fun _ => rfl
  map_mul' _ _ := MonoidHom.ext fun _ => rfl

theorem include_exists (a : J) : ∃ b, valueHom D hg A b = includeValue D A a := by
  apply value_exists D hg A
  · intro w x
    exact (congrArg (fun y => a.val.val (ofAdd y)) (restrict_weyl D w x)).trans
      (a.val.property w (restrict D x))
  · intro L _ _ r i hi
    exact (congrArg (fun y => r (a.val.val (ofAdd y)).val) (restrict_root D i)).trans
      (a.property L r i hi)

def inc : J →* J₁ :=
  lift (includeValue D A) (valueHom D hg A) (value_injective D hg A) (include_exists D hg A)

theorem inc_spec (a : J) (x : X D) :
    value D hg A (inc D hg A a) (ofAdd x) = a.val.val (ofAdd (restrict D x)) :=
  DFunLike.congr_fun (include_exists D hg A a).choose_spec (ofAdd x)

theorem inc_injective : Function.Injective (inc D hg A) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  obtain ⟨x, hx⟩ := restrict_surjective D y.toAdd
  exact (congrArg (fun t => a.val.val (ofAdd t)) hx).symm.trans
    ((inc_spec D hg A a x).symm.trans ((congrArg (fun z => value D hg A z (ofAdd x)) h).trans
      ((inc_spec D hg A b x).trans (congrArg (fun t => b.val.val (ofAdd t)) hx))))

def constUnit : Aˣ →* (coverRing K D.datum A)ˣ := Units.map (ι).toMonoidHom

include hg in
theorem const_descent : Function.Injective (constUnit D A) ∧
    ∀ z : (coverRing K D.datum A)ˣ,
      (∀ w, Units.map (FixedWeil.act ρ A w).toMonoidHom z = z) →
      ∃ a, constUnit D A a = z := by
  obtain ⟨hW, hu⟩ := weylOrderUnit K D.I D.X D.Y D.datum D.base hg
  let := Fintype.ofFinite D.datum.weylGroup
  have h := trace_descent ρ A (fun _ _ h => Subtype.ext h) (toralInvariantAction_fixed K D.datum)
    (by simpa only [map_natCast, Nat.card_eq_fintype_card] using
      hu.map (algebraMap K (toralInvariants K D.datum)))
  exact ⟨Units.map_injective (f := (ι).toMonoidHom) h.1, units_descent ρ A h⟩

theorem proj_exists (b : J₁) (q : Multiplicative (Q D)) :
    ∃ a, constUnit D A a = value D hg A b (ofAdd (quotientChars D q.toAdd)) := by
  apply (const_descent D hg A).2
  intro w
  rw [← value_act, weyl_quotientChars]

def projChar (b : J₁) : Multiplicative (Q D) →* Aˣ :=
  lift ((value D hg A b).comp (quotientChars D).toAddMonoidHom.toMultiplicative)
    (constUnit D A) (const_descent D hg A).1 (proj_exists D hg A b)

theorem proj_spec (b : J₁) (q : Q D) :
    constUnit D A (projChar D hg A b (ofAdd q)) =
      value D hg A b (ofAdd (quotientChars D q)) :=
  (proj_exists D hg A b (ofAdd q)).choose_spec

def proj : J₁ →* (Multiplicative (Q D) →* Aˣ) where
  toFun := projChar D hg A
  map_one' := by
    apply MonoidHom.ext
    intro q
    apply (const_descent D hg A).1
    refine (proj_spec D hg A 1 q.toAdd).trans ?_
    exact (DFunLike.congr_fun (map_one (valueHom D hg A)) (ofAdd (quotientChars D q.toAdd))).trans
      (map_one (constUnit D A)).symm
  map_mul' a b := by
    apply MonoidHom.ext
    intro q
    apply (const_descent D hg A).1
    refine (proj_spec D hg A (a * b) q.toAdd).trans ?_
    refine (DFunLike.congr_fun (map_mul (valueHom D hg A) a b)
      (ofAdd (quotientChars D q.toAdd))).trans ?_
    exact ((map_mul (constUnit D A) (projChar D hg A a q) (projChar D hg A b q)).trans
      (congrArg₂ (· * ·) (proj_spec D hg A a q.toAdd) (proj_spec D hg A b q.toAdd))).symm

private theorem factor_value {M : Type u} [Group M] (f : Multiplicative (X D) →* M)
    (h : ∀ q, f (ofAdd (quotientChars D q)) = 1) :
    ∃ a : Multiplicative D.X →* M, ∀ x, a (ofAdd (restrict D x)) = f (ofAdd x) := by
  let s := LinearMap.inr ℤ (Q D) D.X
  refine ⟨f.comp s.toAddMonoidHom.toMultiplicative, fun x => ?_⟩
  have he : ofAdd (s (restrict D x)) * ofAdd (quotientChars D x.1) = ofAdd x := by
    apply congrArg ofAdd
    apply Prod.ext
    · exact zero_add x.1
    · change x.1.val + x.2 + -x.1.val = x.2
      abel
  have e := congrArg f he
  rw [map_mul, h, mul_one] at e
  exact e

private theorem of_factor (b : J₁) (a : Multiplicative D.X →* (coverRing K D.datum A)ˣ)
    (ha : ∀ x, a (ofAdd (restrict D x)) = value D hg A b (ofAdd x)) :
    ∃ z, inc D hg A z = b := by
    have hf : a ∈ fixedPoints K D.datum A := by
      intro w y
      obtain ⟨x, rfl⟩ := restrict_surjective D y
      exact (congrArg (fun t => a (ofAdd t)) (restrict_weyl D w x).symm).trans
        ((ha (weylEquiv D w • x)).trans ((value_act D hg A b w x).trans
          (congrArg (Units.map (FixedWeil.act ρ A w).toMonoidHom) (ha x).symm)))
    have hr : (⟨a, hf⟩ : fixedPoints K D.datum A) ∈ rootPoints K D.datum A := by
      intro L _ _ r i hi
      have e := (congrArg (fun t => a (ofAdd t)) (restrict_root D i).symm).trans (ha (root D i))
      exact (congrArg (fun z => r (Units.val z)) e).trans (value_root D hg A b r i hi)
    let z : J := ⟨⟨a, hf⟩, hr⟩
    exact ⟨z, value_injective D hg A
      (MonoidHom.ext fun x => (inc_spec D hg A z x.toAdd).trans (ha x.toAdd))⟩

private theorem proj_inc (a : J) : proj D hg A (inc D hg A a) = 1 := by
    apply MonoidHom.ext
    intro q
    apply (const_descent D hg A).1
    refine (proj_spec D hg A (inc D hg A a) q.toAdd).trans
      ((inc_spec D hg A a (quotientChars D q.toAdd)).trans ?_)
    exact (congrArg (fun t => a.val.val (ofAdd t)) (restrict_quotientChars D q.toAdd)).trans
      ((map_one a.val.val).trans (map_one (constUnit D A)).symm)

private theorem trivial_on_quotient (b : J₁) (hb : proj D hg A b = 1) (q : Q D) :
    value D hg A b (ofAdd (quotientChars D q)) = 1 :=
  (proj_spec D hg A b q).symm.trans
    ((congrArg (constUnit D A) (DFunLike.congr_fun hb (ofAdd q))).trans
      (map_one (constUnit D A)))

theorem proj_exact (b : J₁) :
    proj D hg A b = 1 ↔ ∃ a, inc D hg A a = b :=
  ⟨fun hb => Exists.elim
    (factor_value D (value D hg A b) (trivial_on_quotient D hg A b hb))
    (of_factor D hg A b),
   fun h => Exists.elim h fun a ha =>
     (congrArg (proj D hg A) ha).symm.trans (proj_inc D hg A a)⟩

def liftValue : (Multiplicative D.X →* Aˣ) →*
    (Multiplicative (X D) →* (coverRing K D.datum A)ˣ) where
  toFun χ := (constUnit D A).comp
    (χ.comp (-(LinearMap.snd ℤ (Q D) D.X)).toAddMonoidHom.toMultiplicative)
  map_one' := MonoidHom.ext fun _ => map_one (constUnit D A)
  map_mul' _ _ := MonoidHom.ext fun _ => map_mul (constUnit D A) _ _

theorem liftValue_exists (χ : Multiplicative D.X →* Aˣ) :
    ∃ b, valueHom D hg A b = liftValue D A χ := by
  apply value_exists D hg A
  · intro w x
    refine (congrArg (fun y => constUnit D A (χ (ofAdd (-y)))) (snd_weyl D w x)).trans ?_
    apply Units.ext
    change (1 : toralAlgebra K D.X) ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd (-x.2))).val =
      (ρ w) 1 ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd (-x.2))).val
    rw [map_one]
  · intro L _ _ r i _
    have he : constUnit D A (χ (ofAdd (-(0 : D.X)))) = 1 := by
      rw [neg_zero]
      exact (congrArg (constUnit D A) (map_one χ)).trans (map_one (constUnit D A))
    exact (congrArg (fun z => r (Units.val z)) he).trans (map_one r)

def torusLift : (Multiplicative D.X →* Aˣ) →* J₁ :=
  lift (liftValue D A) (valueHom D hg A) (value_injective D hg A) (liftValue_exists D hg A)

theorem torusLift_spec (χ : Multiplicative D.X →* Aˣ) (x : X D) :
    value D hg A (torusLift D hg A χ) (ofAdd x) = constUnit D A (χ (ofAdd (-x.2))) :=
  DFunLike.congr_fun (liftValue_exists D hg A χ).choose_spec (ofAdd x)

theorem proj_torusLift (χ : Multiplicative D.X →* Aˣ) (q : Q D) :
    proj D hg A (torusLift D hg A χ) (ofAdd q) = χ (ofAdd q.val) := by
  apply (const_descent D hg A).1
  exact (proj_spec D hg A (torusLift D hg A χ) q).trans
    ((torusLift_spec D hg A χ (quotientChars D q)).trans
    (congrArg (fun x => constUnit D A (χ (ofAdd x))) (neg_neg q.val)))

variable {A}

theorem value_map (f : A ⟶ A') (b : J₁) (x : X D) :
    value D hg A' (rootMap ((F).map f) b) (ofAdd x) =
      Units.map (coverMap f).toMonoidHom (value D hg A b (ofAdd x)) :=
  Units.ext (cover_natural D hg f (b.val.val (ofAdd x)).val)

theorem const_map (f : A ⟶ A') (z : Aˣ) :
    constUnit D A' (Units.map f.hom.toRingHom.toMonoidHom z) =
      Units.map (coverMap f).toMonoidHom (constUnit D A z) := Units.ext rfl

def inclusion : rootFunctor K D.datum ⟶ (F) ⋙ rootFunctor K (datum D) where
  app A := GrpCat.ofHom (inc D hg A)
  naturality A A' f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply value_injective D hg A'
    apply MonoidHom.ext
    intro x
    exact (inc_spec D hg A' (rootMap f a) x.toAdd).trans
      ((congrArg (Units.map (coverMap f).toMonoidHom) (inc_spec D hg A a x.toAdd).symm).trans
        (value_map D hg f (inc D hg A a) x.toAdd).symm)

def projection : (F) ⋙ rootFunctor K (datum D) ⟶
    Diagonalizable.functor (CommRingCat.of (toralInvariants K D.datum)) (Q D) where
  app A := GrpCat.ofHom (proj D hg A)
  naturality A A' f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro b
    apply MonoidHom.ext
    intro q
    apply (const_descent D hg A').1
    exact (proj_spec D hg A' (rootMap ((F).map f) b) q.toAdd).trans
      ((value_map D hg f b (quotientChars D q.toAdd)).trans
        ((congrArg (Units.map (coverMap f).toMonoidHom) (proj_spec D hg A b q.toAdd).symm).trans
          (const_map D f (proj D hg A b q)).symm))

def sectionMap : Diagonalizable.functor (CommRingCat.of (toralInvariants K D.datum)) D.X ⟶
    (F) ⋙ rootFunctor K (datum D) where
  app A := GrpCat.ofHom (torusLift D hg A)
  naturality A A' f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro χ
    apply value_injective D hg A'
    apply MonoidHom.ext
    intro x
    let χ' : Multiplicative D.X →* Aˣ := χ
    exact (torusLift_spec D hg A' ((Units.map f.hom.toRingHom.toMonoidHom).comp χ') x.toAdd).trans
      ((const_map D f (χ' (ofAdd (-x.toAdd.2)))).trans
        ((congrArg (Units.map (coverMap f).toMonoidHom)
          (torusLift_spec D hg A χ' x.toAdd).symm).trans
          (value_map D hg f (torusLift D hg A χ') x.toAdd).symm))

end AuxiliaryRoot

open AuxiliaryRoot

set_option maxHeartbeats 1000000 in
theorem auxiliaryRootSequence : AuxiliaryRootSequenceStatement.{u,v} := by
  intro K _ D hg α hα
  have he : α = auxiliaryBase K D := AlgHom.ext fun f => Subtype.ext (hα f)
  subst α
  intro F J J₁ T C
  refine ⟨AuxiliaryRoot.inclusion D hg, projection D hg, sectionMap D hg, fun A =>
    ⟨inc_injective D hg A, proj_exact D hg A, proj_torusLift D hg A, cover D hg A,
      cover_tmul D hg A, ?_, ?_⟩⟩
  · intro a x
    exact congrArg Units.val (inc_spec D hg A a x)
  · intro b q
    exact congrArg Units.val (proj_spec D hg A b q).symm

end Langlands.Ngo.Local
