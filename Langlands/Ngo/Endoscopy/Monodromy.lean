import Langlands.Ngo.Endoscopy.Induction
import Langlands.Ngo.Endoscopy.Pointed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Geometric frames of discrete étale torsors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Ngo.EtaleRightTorsor

open Langlands.AlgebraicGeometry.FiniteEtale

universe u v

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  {D E : Type v} [Group D] [Group E]

/-- A frame in the geometric fibre. -/
abbrev Frame (P : EtaleRightTorsor X D) (x : Spec (.of Ω) ⟶ X) := P.F.obj (op (Over.mk x))

/-- Evaluation of a loop on a geometric fibre of a finite étale cover. -/
def transport {x : Spec (.of Ω) ⟶ X} (γ : endoscopicPiOne x) (Y : Cover X)
    (y : Fiber x Y) : Fiber x Y := γ.asIso.hom.app Y y

/-- A section on a finite étale cover witnesses the transport of a frame at `x`.
The fundamental group acts on the left and frame changes act on the right. -/
def HasMonodromy (P : EtaleRightTorsor X D) (x : Spec (.of Ω) ⟶ X)
    (p : P.Frame x) (ρ : endoscopicPiOne x →* D) : Prop :=
  IsLocallyConstant ρ ∧
  ∃ (Y : Cover X) (y : Fiber x Y) (s : P.F.obj (op Y.obj)),
    P.F.map y.op s = p ∧ ∀ γ : endoscopicPiOne x,
      P.F.map (transport γ Y y).op s =
        P.act p (LocallyConstant.const _ (ρ γ))

variable {P : EtaleRightTorsor X D} {Q : EtaleRightTorsor X E} {x : Spec (.of Ω) ⟶ X}
  {p : P.Frame x} {ρ : endoscopicPiOne x →* D} {f : D →* E}

/-- Transport commutes with a change of structure group. -/
theorem HasMonodromy.change (hp : P.HasMonodromy x p ρ) (a : ChangeOfGroup P Q f) :
    Q.HasMonodromy x (a.map.app (op (Over.mk x)) p) (f.comp ρ) := by
  obtain ⟨hl, Y, y, s, hy, h⟩ := hp
  refine ⟨hl.comp f, Y, y, a.map.app (op Y.obj) s, ?_, ?_⟩
  · rw [← NatTrans.naturality_apply, hy]
  · intro γ
    rw [← NatTrans.naturality_apply, h, a.map_act]
    rfl

/-- Translating the frame on the right by `d` conjugates the transport by `d⁻¹`. -/
theorem HasMonodromy.translate (hp : P.HasMonodromy x p ρ) (d : D) :
    P.HasMonodromy x (P.act p (LocallyConstant.const _ d))
      ((MulAut.conj d⁻¹).toMonoidHom.comp ρ) := by
  obtain ⟨hl, Y, y, s, hy, h⟩ := hp
  refine ⟨hl.comp (MulAut.conj d⁻¹), Y, y, P.act s (LocallyConstant.const _ d), ?_, ?_⟩
  · rw [P.restrict_act, hy]
    rfl
  · intro γ
    rw [P.restrict_act, h, P.act_mul, P.act_mul]
    apply congrArg (P.act p)
    ext z
    change ρ γ * d = d * (d⁻¹ * ρ γ * (d⁻¹)⁻¹)
    rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a frame back precomposes its monodromy with the map of fundamental groups. -/
theorem HasMonodromy.pullback {X' : Scheme.{u}} (g : X' ⟶ X) (t : Spec (.of Ω) ⟶ X')
    {p : P.Frame (t ≫ g)} {ρ : endoscopicPiOne (t ≫ g) →* D}
    (hp : P.HasMonodromy (t ≫ g) p ρ) :
    (P.pullback g).HasMonodromy t p (ρ.comp (fundamentalGroupMap g t (t ≫ g) rfl
      (geometricFiberFinite t) (geometricFiberFinite (t ≫ g)))) := by
  obtain ⟨hl, Y, y, s, hy, h⟩ := hp
  let Z := (pullbackFunctor g).obj Y
  let r : (Over.map g).obj Z.obj ⟶ Y.obj :=
    Over.homMk (Limits.pullback.fst Y.obj.hom g) Limits.pullback.condition
  let e := pullbackFiberEquiv g t (t ≫ g) rfl Y
  have hs (z : Fiber (t ≫ g) Y) :
      (P.pullback g).F.map (e z).op (P.F.map r.op s) = P.F.map z.op s := by
    have he : (Over.map g).map (e z) ≫ r = z := by
      ext
      exact pullbackFiberEquiv_apply_left_fst g t (t ≫ g) rfl Y z
    change P.F.map ((Over.map g).map (e z)).op (P.F.map r.op s) = _
    rw [← types_comp_apply, ← P.F.map_comp, ← op_comp, he]
    rfl
  refine ⟨hl.comp_continuous (continuous_fundamentalGroupMap g t (t ≫ g) rfl _ _),
    Z, e y, P.F.map r.op s, (hs y).trans hy, ?_⟩
  intro γ
  let φ := fundamentalGroupMap g t (t ≫ g) rfl (geometricFiberFinite t)
    (geometricFiberFinite (t ≫ g))
  have he : e (transport (φ γ) Y y) = transport γ Z (e y) :=
    pullbackFiberEquiv_smul g t (t ≫ g) rfl _ _ γ Y y
  rw [← he, hs, h]
  rfl

/-- Realization of discrete monodromy and the classification of torsors with a
finite étale frame. The last clause supplies such a frame on a normal base. -/
def MonodromyStatement : Prop :=
  ∀ {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (D : Type v) [Group D],
    (∀ ρ : endoscopicPiOne x →* D, IsLocallyConstant ρ →
      ∃ (P : EtaleRightTorsor X D) (p : P.Frame x), P.HasMonodromy x p ρ) ∧
    (∀ (P : EtaleRightTorsor X D) (p : P.Frame x) (ρ σ : endoscopicPiOne x →* D),
      P.HasMonodromy x p ρ → P.HasMonodromy x p σ → ρ = σ) ∧
    (∀ (P : EtaleRightTorsor X D) (p : P.Frame x) (ρ : endoscopicPiOne x →* D),
      P.HasMonodromy x p ρ → ∀ {E : Type v} [Group E] (f : D →* E)
        (Q : EtaleRightTorsor X E) (q : Q.Frame x), Q.HasMonodromy x q (f.comp ρ) →
        ∃! a : ChangeOfGroup P Q f, a.map.app (op (Over.mk x)) p = q) ∧
    ((∀ z : X, IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z)) →
      ∀ P : EtaleRightTorsor X D, Nonempty (P.Frame x) ∧
        ∀ p : P.Frame x, ∃ ρ, P.HasMonodromy x p ρ)

end Langlands.Ngo.EtaleRightTorsor
