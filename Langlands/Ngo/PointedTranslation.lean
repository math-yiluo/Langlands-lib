import Langlands.Ngo.PointedMonodromy

/-! # Change of frame and lift in the twisted Weyl cover -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
  {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut}

/-- Two frames over a one-point test differ by a unique constant label. -/
theorem EtaleRightTorsor.existsUnique_const (ρ : EtaleRightTorsor S D) {T : Over S}
    [Nonempty T.left] [Subsingleton T.left] (s t : ρ.F.obj (op T)) :
    ∃! d : D, ρ.act s (LocallyConstant.const T.left d) = t := by
  obtain ⟨d, hd, hu⟩ := ρ.simply_transitive s t
  obtain ⟨x⟩ := ‹Nonempty T.left›
  refine ⟨d x, ?_, fun e he => congrArg (fun k : LocallyConstant T.left D => k x) (hu _ he)⟩
  have hc : LocallyConstant.const T.left (d x) = d := by
    ext y
    exact congrArg d (Subsingleton.elim x y)
  exact (congrArg (ρ.act s) hc).trans hd

namespace ToralTwist

attribute [local instance] finite_weylGroup

/-- A frame of the outer torsor together with a Cartan point in that twist. -/
@[ext] structure Pointing (A : ToralTwist f ρ a) (T : Over S) where
  frame : ρ.F.obj (op T)
  lift : T ⟶ A.space.bundle

variable {A : ToralTwist f ρ a} {T U : Over S}

/-- Restrict both the frame and the lift. -/
def Pointing.restrict (t : A.Pointing T) (m : U ⟶ T) : A.Pointing U :=
  ⟨ρ.F.map m.op t.frame, m ≫ t.lift⟩

namespace Weyl

variable (W : A.Weyl)

/-- The right action of the semidirect product uses the original frame to
interpret the inverse Weyl label. -/
def translate (t : A.Pointing T) (q : P.weylGroup ⋊[weylAction a] D) : A.Pointing T where
  frame := ρ.act t.frame (LocallyConstant.const T.left q.right)
  lift := W.action.act (W.chart t.frame (ConstantFinite.point T q.left⁻¹)) t.lift

@[simp] theorem translate_cover (t : A.Pointing T) (q : P.weylGroup ⋊[weylAction a] D) :
    (W.translate t q).lift ≫ A.cover = t.lift ≫ A.cover :=
  W.point_cover _ _ _

@[simp] theorem translate_one (t : A.Pointing T) : W.translate t 1 = t := by
  apply Pointing.ext
  · exact ρ.act_one _
  · simp only [translate, SemidirectProduct.one_left, inv_one, ConstantFinite.point_one,
      map_one, SchemeAction.act_one]

theorem translate_mul (t : A.Pointing T) (q r : P.weylGroup ⋊[weylAction a] D) :
    W.translate t (q * r) = W.translate (W.translate t q) r := by
  apply Pointing.ext
  · exact (ρ.act_mul t.frame (LocallyConstant.const T.left q.right)
      (LocallyConstant.const T.left r.right)).symm
  · simp only [translate, SemidirectProduct.mul_left, mul_inv_rev, ← map_inv,
      W.changeFrame, ← SchemeAction.act_mul, ← map_mul, ConstantFinite.point_mul]

theorem restrict_translate (t : A.Pointing T) (q : P.weylGroup ⋊[weylAction a] D) (m : U ⟶ T) :
    (W.translate t q).restrict m = W.translate (t.restrict m) q := by
  apply Pointing.ext
  · exact ρ.restrict_act m t.frame (LocallyConstant.const T.left q.right)
  · simp only [Pointing.restrict, translate, SchemeAction.naturality, W.naturality,
      ConstantFinite.comp_point]

/-- Simple transitivity for the two choices together, given simple transitivity
on lifts in the first frame. -/
theorem existsUnique_translate [Nonempty T.left] [Subsingleton T.left] (t t' : A.Pointing T)
    (hw : ∃! w : P.weylGroup,
      W.action.act (W.chart t.frame (ConstantFinite.point T w)) t.lift = t'.lift) :
    ∃! q, W.translate t q = t' := by
  obtain ⟨w, h, hu⟩ := hw
  obtain ⟨d, hd, hd'⟩ := ρ.existsUnique_const t.frame t'.frame
  refine ⟨⟨w⁻¹,d⟩, Pointing.ext hd ?_, fun q hq => ?_⟩
  · simpa only [translate, inv_inv] using h
  · apply SemidirectProduct.ext
    · exact inv_eq_iff_eq_inv.mp (hu q.left⁻¹ (congrArg Pointing.lift hq))
    · exact hd' q.right (congrArg Pointing.frame hq)

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] {r : Spec (CommRingCat.of F) ⟶ S}
  (t : A.Pointing (geometricTest r Ω))
  (π : (Ω ≃ₐ[F] Ω) →* P.weylGroup ⋊[weylAction a] D)

/-- The two equations for pointed monodromy form a single translation equation. -/
theorem isPointedMonodromy_iff : W.IsPointedMonodromy r t.frame t.lift π ↔
    ∀ σ, t.restrict (geometricGalois r σ) = W.translate t (π σ) := by
  constructor
  · intro h σ
    exact Pointing.ext (h σ).1 (h σ).2
  · intro h σ
    exact ⟨congrArg Pointing.frame (h σ), congrArg Pointing.lift (h σ)⟩

/-- Changing both choices conjugates the pointed monodromy by the inverse label. -/
theorem isPointedMonodromy_translate (q : P.weylGroup ⋊[weylAction a] D)
    (h : W.IsPointedMonodromy r t.frame t.lift π) :
    W.IsPointedMonodromy r (W.translate t q).frame (W.translate t q).lift
      ((MulAut.conj q⁻¹).toMonoidHom.comp π) := by
  rw [W.isPointedMonodromy_iff] at h ⊢
  intro σ
  rw [W.restrict_translate, h σ, ← W.translate_mul, ← W.translate_mul]
  simp [mul_assoc]

end Weyl
end ToralTwist
end Langlands.Ngo
