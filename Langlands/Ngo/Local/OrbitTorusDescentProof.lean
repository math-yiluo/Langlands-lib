import Langlands.Ngo.Local.OrbitTorusDescent
import Langlands.Ngo.Local.PointedOrbitDescentProof

/-! # Descent of equivariant characters and their integral lifts -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u v w z t r s

variable {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C]
    {L : Type w} [Field L] [Algebra F L] {W : Type z} [Group W]
    {I : Type t} [Group I] {X : Type s} [AddCommGroup X]
    (ρ : W →* (C →ₐ[F] C)) (τ : W →* (X ≃ₗ[ℤ] X)) (x : C →ₐ[F] L)

private theorem eval_translate (q : orbitTorus ρ τ) (w : W) (m : Multiplicative X) :
    x (ρ w (q.val m : C)) = (orbitPointEval ρ τ x q (ofAdd (τ w m.toAdd)) : L) := by
  change _ = x (q.val (ofAdd (τ w m.toAdd)) : C)
  rw [q.property w m.toAdd]
  rfl

private theorem eval_injective (hinj : Function.Injective (orbitEvaluation ρ x)) :
    Function.Injective (orbitPointEval ρ τ x) := by
  intro q q' h
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply Units.ext
  apply hinj
  funext w
  change x (ρ w (q.val m : C)) = x (ρ w (q'.val m : C))
  rw [eval_translate, eval_translate, h]

private theorem eval_surj (θ : I →* (L ≃ₐ[F] L)) (π : I →* W)
    (hinj : Function.Injective (orbitEvaluation ρ x))
    (hs : ∀ p : W → L, (∃! a, orbitEvaluation ρ x a = p) ↔
      ∀ i w, θ i (p w) = p (π i * w))
    (p : Multiplicative X →* Lˣ)
    (hp : ∀ i m, p (ofAdd (τ (π i) m)) = Units.map (θ i).toMonoidHom (p (ofAdd m))) :
    p ∈ (orbitPointEval ρ τ x).range := by
  have lift (m : Multiplicative X) : ∃ a : C,
      ∀ w, x (ρ w a) = (p (ofAdd (τ w m.toAdd)) : L) := by
    let b := fun w => (p (ofAdd (τ w m.toAdd)) : L)
    have hb : ∀ i w, θ i (b w) = b (π i * w) := by
      intro i w
      dsimp only [b]
      rw [map_mul, LinearEquiv.mul_apply, hp]
      rfl
    obtain ⟨a, ha, _⟩ := (hs b).mpr hb
    exact ⟨a, fun w => congrFun ha w⟩
  choose a ha using lift
  let f : Multiplicative X →* C :=
    { toFun := a
      map_one' := by
        apply hinj
        funext w
        change x (ρ w (a 1)) = x (ρ w 1)
        simp [ha]
      map_mul' := by
        intro m n
        apply hinj
        funext w
        change x (ρ w (a (m * n))) = x (ρ w (a m * a n))
        simp [ha] }
  have hf : f.toHomUnits ∈ orbitTorus ρ τ := by
    intro w m
    apply Units.ext
    change a (ofAdd (τ w m)) = ρ w (a (ofAdd m))
    apply hinj
    funext g
    change x (ρ g (a (ofAdd (τ w m)))) = x (ρ g (ρ w (a (ofAdd m))))
    change _ = x ((ρ g * ρ w) (a (ofAdd m)))
    rw [← map_mul, ha, ha, map_mul, LinearEquiv.mul_apply]
    rfl
  refine ⟨⟨f.toHomUnits, hf⟩, ?_⟩
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change x (a m) = (p m : L)
  simpa using ha m 1

variable (R : Type r) [CommRing R] [Algebra R F] [Algebra R C] [IsScalarTower R F C]

private def orbitGeneric (q : orbitTorus (integralOrbitAction ρ R) τ) : orbitTorus ρ τ :=
  ⟨(Units.map (integralClosure R C).val.toMonoidHom).comp q.val, by
    intro w m
    rw [MonoidHom.comp_apply, q.property w m]
    rfl⟩

private theorem orbitGeneric_injective : Function.Injective (orbitGeneric ρ τ R) := by
  intro q q' h
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun b : orbitTorus ρ τ => (b.val m : C)) h

private theorem orbitGeneric_lift (q : orbitTorus ρ τ) (h : ∀ m, IsIntegral R (q.val m : C)) :
    ∃ q', orbitGeneric ρ τ R q' = q := by
  let a : Multiplicative X →* integralClosure R C :=
    { toFun := fun m => ⟨q.val m, h m⟩
      map_one' := Subtype.ext (by change (q.val 1 : C) = 1; simp)
      map_mul' := fun m n => Subtype.ext (by change (q.val (m*n) : C) = _; rw [map_mul]; rfl) }
  have ha : a.toHomUnits ∈ orbitTorus (integralOrbitAction ρ R) τ := by
    intro w m
    apply Units.ext
    apply Subtype.ext
    exact congrArg Units.val (q.property w m)
  refine ⟨⟨a.toHomUnits, ha⟩, ?_⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  exact Units.ext rfl

theorem orbitTorusDescent : OrbitTorusDescentStatement.{u,v,w,z,t,r,s} := by
  intro F _ C _ _ _ L _ _ _ _ W _ _ I _ X _ ρ τ x θ π hd hx hθ hπ
  obtain ⟨hinj, hs, hint⟩ := pointedOrbitDescent.{u,v,w,z,t,r} ρ x θ π hd hx hθ hπ
  intro descends
  have hei := eval_injective ρ τ x hinj
  have hmem (p) : p ∈ (orbitPointEval ρ τ x).range ↔ descends p := by
    refine ⟨?_, eval_surj ρ τ x θ π hinj hs p⟩
    rintro ⟨q, rfl⟩ i m
    apply Units.ext
    change x (q.val (ofAdd (τ (π i) m)) : C) = θ i (x (q.val (ofAdd m) : C))
    rw [q.property, hπ]
    rfl
  refine ⟨hei, hmem, ?_⟩
  intro R _ _ _ _ _ _
  refine ⟨hei.comp (orbitGeneric_injective ρ τ R), ?_⟩
  intro p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(hmem _).mp ⟨orbitGeneric ρ τ R q, rfl⟩, ?_⟩
    intro m
    exact IsIntegral.map x (show IsIntegral R ((q.val m : integralClosure R C) : C) from
      (q.val m : integralClosure R C).property)
  · rintro ⟨hp, hi⟩
    obtain ⟨q, rfl⟩ := (hmem p).mpr hp
    have hq (m) : IsIntegral R (q.val m : C) := by
      apply (hint R _).mpr
      intro w
      rw [eval_translate]
      exact hi _
    obtain ⟨q', hq'⟩ := orbitGeneric_lift ρ τ R q hq
    exact ⟨q', congrArg (orbitPointEval ρ τ x) hq'⟩

end Langlands.Ngo.Local
