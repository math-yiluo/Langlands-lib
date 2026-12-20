import Langlands.Endoscopy.Classical.ReflectionStatement
import Langlands.Endoscopy.Classical.ReflectionAssembly

/-! # Equivariance and normalization for the maximal classical reflection -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Matrix Parameter Parameter.LocalKind Parameter.UnitaryExtension Representation
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open CoTempered.MainDiagram GenericIntertwining

universe u

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {k n : ℕ}
  (X : LRep nonarchimedean (base F) k) (Y : LRep nonarchimedean (base F) n)

/-- Induction over the trivial field extension, in the common closure. -/
private def baseSections : Mat (Fin k) (Fin n) ≃ₗ[ℂ] sections X Y where
  toFun P := ⟨fun x => mixed X.val Y.val x P, by
    intro h x
    change mixed X.val Y.val (h.val*x) P = mixed X.val Y.val h.val (mixed X.val Y.val x P)
    rw [map_mul]; rfl⟩
  invFun f := f.val 1
  left_inv P := by simp
  right_inv f := by
    apply Subtype.ext
    funext x
    let h : langlands F (baseExtension F) := ⟨x,x.1.property⟩
    have e := (f.property h 1).symm
    rw [mul_one] at e
    exact e
  map_add' := by intros; apply Subtype.ext; funext x; simp
  map_smul' := by intros; apply Subtype.ext; funext x; simp

private theorem baseSections_action (x : base F × SL₂) (P : Mat (Fin k) (Fin n)) :
    baseSections X Y (mixed X.val Y.val x P) =
      coind (langlands F (baseExtension F)).subtype (rectangular X Y) x (baseSections X Y P) := by
  apply Subtype.ext
  funext y
  change mixed X.val Y.val y (mixed X.val Y.val x P) = mixed X.val Y.val (y*x) P
  rw [map_mul]; rfl

end

theorem isometryGrades : IsometryGrades.{u} := by
  intro p hp F k n X Y q η hi hd s U hU b
  refine ⟨(q.gradesEquiv s U).symm.trans
    ((baseSections X Y).prodCongr (squareCoords k (-q.ε))), ?_⟩
  intro x z
  obtain ⟨P,rfl⟩ := (q.gradesEquiv s U).surjective z
  change ((q.gradesEquiv s U).symm.trans
    ((baseSections X Y).prodCongr (squareCoords k (-q.ε)))) (b.dualAction X.val s U hU x (q.gradesEquiv s U P)) = _
  rw [b.dualAction_grades]
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.symm_apply_apply]
  exact Prod.ext (baseSections_action X Y x P.1) (squareL_act (-q.ε) X x P.2)

private theorem fromQuadraticSplit {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {k n : ℕ} (h : Module.finrank F.Carrier E.field = 2)
    (w : base F) (hw : w ∉ sub F E)
    (X : LRep nonarchimedean (weilSubgroup F E) k)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (base F × SL₂) V)
    {g : langlands F E →* (Sq (Fin k))ˣ} {m : langlands F E →* (Sq (Fin n))ˣ}
    (hg : g = X.val.comp (project F E)) (hm : m = Y.val.comp (project F E))
    (e : V ≃ₗ[ℂ] coindV (langlands F E).subtype (mixed g m) × Sq (Fin k))
    (he : ∀ x z, e (ρ x z) = (coind (langlands F E).subtype (mixed g m) x (e z).1,
      Unitary.asai ((index_langlands F E).trans h) (w,1) hw (-(Unitary.pinned n).ε) g x (e z).2)) :
    SplitsAs ρ X Y (asaiL n h w hw X) := by
  subst g m
  refine ⟨e.trans ((LinearEquiv.refl ℂ _).prodCongr (flatten k k)), ?_⟩
  intro x z
  simp only [LinearEquiv.trans_apply, he, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  exact Prod.ext rfl (asaiL_act n h w hw X x (e z).2)

theorem unitaryGrades : UnitaryGrades.{u} := by
  intro p hp F E k n h w hw X Y s hs l a v U hm hθ
  exact fromQuadraticSplit h w hw X Y (a.dualRep v U hm hθ)
    (Unitary.first_ofSection l _ s) ((Unitary.middle_ofSection l _ s).trans hs)
    (a.split (w,1) hw v U) (a.split_action (w,1) hw v U hm hθ)

theorem reflectionConstants : ReflectionConstants.{u} := by
  intro p hp F f k r d ψ μ D S T
  refine ⟨D.fields_refine μ S T, D.weylLambda_count μ S, ?_⟩
  intro B C R hb hc
  have hi := induction_constant μ (inducing μ D).measure D S B C R hb hc
  have hw := (source_constants μ D S R B C hb hc).2
  refine ⟨hi, hw, ?_⟩
  intro v hv z
  unfold sourceMaximal at hw ⊢
  rw [hi, hw, dimension]
  exact classical_coefficient μ (inducing μ D).measure D S B C R hb hc v hv z

theorem reflection : ReflectionStatement.{u} :=
  ⟨isometryGrades, unitaryGrades, reflectionConstants⟩

namespace SplitsAs

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {k n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (base F × SL₂) V}
  {X : LRep nonarchimedean (weilSubgroup F E) k}
  {Y : LRep nonarchimedean (weilSubgroup F E) n}
  {R : LRep nonarchimedean (base F) d}

/-- In a basis realizing the refined parameter, the quotient splits into
one induced summand per residual block and the same pure summand. -/
theorem assemble (h : SplitsAs ρ X Y R)
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {Z : ∀ i, LRep nonarchimedean (weilSubgroup F E) (m i)}
    {χ : ι → weilSubgroup F E →ₜ* ℂˣ} (a : Assembly Y Z χ) :
    ∃ e : V ≃ₗ[ℂ] (∀ i, sections X (twistL (χ i) (Z i))) × (Fin d → ℂ), ∀ x v,
      e (ρ x v) =
        (fun i => coind (langlands F E).subtype (rectangular X (twistL (χ i) (Z i))) x ((e v).1 i),
          (R.val x).val *ᵥ (e v).2) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b.trans ((assembled X a).prodCongr (LinearEquiv.refl ℂ _)), ?_⟩
  intro x v
  simp only [LinearEquiv.trans_apply, hb, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  exact Prod.ext (funext (assembled_action a X x (b v).1)) rfl

/-- Specialization on the geometric norm graph, including the derivatives
of the two projections along the upper unipotent subgroup of Deligne SL₂. -/
theorem weilDeligne (h : SplitsAs ρ X Y R) :
    let Q := geometricPair.{u,u} F (baseExtension F) R
    ∃ e : V ≃ₗ[ℂ] geometric X Y × Q,
      (∀ w v, e (ρ (graph F w) v) =
        ((geometric X Y).representation w (e v).1, Q.representation w (e v).2)) ∧
      (∀ v w i, HasDerivAt (fun z => ((e (ρ (1,deligneRoot z) v)).1.val w).down i)
        ((((geometric X Y).monodromy (e v).1).val w).down i) 0) ∧
      (∀ v i, HasDerivAt (fun z => (e (ρ (1,deligneRoot z) v)).2.down i)
        ((Q.monodromy (e v).2).down i) 0) := by
  intro Q
  obtain ⟨b,hb⟩ := h
  refine ⟨b.trans ((evaluateEquiv X Y).prodCongr ULift.moduleEquiv.symm), ?_, ?_, ?_⟩
  · intro w v
    simp only [LinearEquiv.trans_apply, hb]
    exact Prod.ext (evaluate_weil X Y (b v).1 w) rfl
  · intro v w i
    simp only [LinearEquiv.trans_apply, hb]
    exact evaluate_monodromy X Y (b v).1 w i
  · intro v i
    simp only [LinearEquiv.trans_apply, hb]
    change HasDerivAt (fun z => (rootAction R z *ᵥ (b v).2) i)
      ((deligneMonodromy R *ᵥ (b v).2) i) 0
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_rootAction R i j).mul_const ((b v).2 j)

end SplitsAs

end Langlands.Endoscopy.ClassicalReflection.Tower
