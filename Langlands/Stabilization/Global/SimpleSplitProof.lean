import Langlands.Stabilization.Global.SimpleSplit

/-! # Signed transport on split blocks is permutation conjugacy -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.EvenOrthogonal (Cuts)
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u w
namespace SimpleSplit
variable {F : Type u} [Field F] {N n r : ℕ} {c d : Cuts n}

private def order (B : BlockMap c d) : Slots d ≃ Slots c where
  toFun := Option.map fun p => (B.perm p.1, if B.sign p.1 = 0 then p.2 else !p.2)
  invFun := Option.map fun p => (B.perm.symm p.1, if B.sign (B.perm.symm p.1) = 0 then p.2 else !p.2)
  left_inv := by
    rintro (_|⟨j,b⟩)
    · rfl
    · by_cases h : B.sign j = 0 <;> simp [h]
  right_inv := by
    rintro (_|⟨j,b⟩)
    · rfl
    · by_cases h : B.sign (B.perm.symm j) = 0 <;> simp [h]

private theorem sizes (B : BlockMap c d) (r : ℕ) (j : Slots d) :
    width c r (order B j) = width d r j := by
  rcases j with _|⟨j,b⟩
  · rfl
  · exact B.size j

private theorem dual_cast {a b : ℕ} (h : a = b) (x : GeneralLinear a F) :
    dual b (cast (congrArg (fun t => GeneralLinear t F) h) x) =
      cast (congrArg (fun t => GeneralLinear t F) h) (dual a x) := by
  subst b
  rfl

private theorem read_blocks (B : BlockMap c d) (x : Bool → c.Blocks F) (y : GeneralLinear r F)
    (j : Slots d) : blocks (transport B x) y j =
      cast (congrArg (fun t => GeneralLinear t F) (sizes B r j)) (blocks x y (order B j)) := by
  rcases j with _|⟨j,b⟩
  · rfl
  · let z : Bool → GeneralLinear (c.width (B.perm j)) F
      | false => x false (B.perm j)
      | true => dual _ (x true (B.perm j))
    have eq (b : Bool) : blocks x y (some (B.perm j, b)) = z b := by cases b <;> rfl
    change _ = cast (congrArg (fun t => GeneralLinear t F) (B.size j))
      (blocks x y (some (B.perm j, if B.sign j = 0 then b else !b)))
    rw [eq]
    cases b <;> by_cases h : B.sign j = 0 <;>
      simp only [blocks, transport, BlockMap.read, h, ite_true, ite_false, Bool.not_true,
        Bool.not_false, z]
    · exact dual_cast (B.size j) (x true (B.perm j))
    · exact dual_cast (B.size j) (x true (B.perm j))
    · exact glTwist_glTwist (1 : F ≃ₐ[F] F) (d.width j) (one_mul 1) (B.read (x false) j)

private theorem cast_entry {a b : ℕ} (h : a = b) (x : GeneralLinear a F) (i j : Fin b) :
    x (finCongr h.symm i) (finCongr h.symm j) =
      (cast (congrArg (fun t => GeneralLinear t F) h) x) i j := by
  subst b
  rfl

private theorem change_display (B : BlockMap c d) (x : Bool → c.Blocks F) (y : GeneralLinear r F)
    (g : GeneralLinear N F) (hg : Displays (width c r) (blocks x y) g) :
    Displays (width d r) (blocks (transport B x) y) g := by
  obtain ⟨a, diag, off⟩ := hg
  let p : (Σ j, Fin (width d r j)) ≃ (Σ j, Fin (width c r j)) :=
    Equiv.sigmaCongr (order B) (fun j => finCongr (sizes B r j).symm)
  refine ⟨p.trans a, ?_, ?_⟩
  · intro j s t
    rw [read_blocks B x y j]
    exact (diag (order B j) _ _).trans (cast_entry (sizes B r j) _ s t)
  · intro j k hjk s t
    exact off _ _ ((order B).injective.ne hjk) _ _

private theorem one_change (g h : GeneralLinear N F) (step : Reorders g h) :
    ∃ σ : Equiv.Perm (Fin N), GeneralLinear.permutation N F σ * g *
        (GeneralLinear.permutation N F σ)⁻¹ = h := by
  obtain ⟨I,m,x,⟨a,ag,og⟩,b,ah,oh⟩ := step
  let σ := a.symm.trans b
  refine ⟨σ, Units.ext ?_⟩
  ext i j
  obtain ⟨⟨s,i⟩,rfl⟩ := b.surjective i
  obtain ⟨⟨t,j⟩,rfl⟩ := b.surjective j
  rw [GeneralLinear.permutation_conjugate_entry]
  have inv (z) : σ.symm (b z) = a z := by simp [σ]
  rw [Equiv.Perm.inv_def, inv, inv]
  by_cases hst : s = t
  · subst t
    exact (ag _ _ _).trans (ah _ _ _).symm
  · exact (og _ _ hst _ _).trans (oh _ _ hst _ _).symm

private theorem changes (g h : GeneralLinear N F) (steps : Relation.EqvGen Reorders g h) :
    ∃ σ : Equiv.Perm (Fin N), GeneralLinear.permutation N F σ * g *
        (GeneralLinear.permutation N F σ)⁻¹ = h := by
  induction steps with
  | rel x y r => exact one_change x y r
  | refl x => exact ⟨1, by simp⟩
  | symm x y _ ih =>
    obtain ⟨σ,rfl⟩ := ih
    exact ⟨σ⁻¹, by rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      mul_assoc, inv_mul_cancel, mul_one]⟩
  | trans x y z _ _ ih jk =>
    obtain ⟨σ,rfl⟩ := ih
    obtain ⟨τ,rfl⟩ := jk
    exact ⟨τ * σ, by simp only [map_mul, mul_inv_rev, mul_assoc]⟩

end SimpleSplit
open SimpleSplit

theorem simpleSplit : SimpleSplitStatement.{u,w} := by
  intro rational F _ N
  refine ⟨?_, changes, ?_⟩
  · intro n r c d B x y g h hg hh
    exact ⟨_, _, _, change_display B x y g hg, hh⟩
  · intro k _ _ _ _ Z e i A
    obtain ⟨cover, criterion⟩ := rational (F := k) (G := GeneralLinear N F)
    have conj (g h : GeneralLinear N F) (r : Relation.EqvGen Reorders g h) : IsConj g h := by
      obtain ⟨σ,e⟩ := changes g h r
      exact isConj_iff.mpr ⟨_,e⟩
    apply criterion Z e i.toMonoidHom
    refine ⟨i.injective, A.ordinary, A.central, A.top,
      cover _ _ _ ?_ (.inl i.surjective), A.relevant, A.lower, ?_, ?_⟩
    · obtain ⟨c, hc, hw, action⟩ := A.identity
      exact ⟨c, hc, hw, fun x => by rw [action, inv_one, one_mul, mul_one]⟩
    · exact fun s t h x => conj _ _ (A.repeated s t h x)
    · intro s c hc
      obtain ⟨hw, act⟩ := A.action s c hc
      exact ⟨hw, fun x => conj _ _ (act x)⟩

end Langlands.Stabilization.Global
