import Langlands.Endoscopy.Rigid.Global.Gerbe
import Langlands.Endoscopy.Rigid.Global.FiniteFactorization

/-! # The finite projections in degree two

The right-hand map in the opening exact sequence of Kaletha,
*Global rigid inner forms*, §3.5, evaluated on an exhaustive tower.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

/-- A continuous normalized two-cocycle with values in one finite quotient of the band. -/
abbrev LevelCocycle :=
  {c : NormalizedTwoCocycle Gal(AlgebraicClosure F/F) (LevelPoints ι i (AlgebraicClosure F)) //
    Continuous c}

/-- Cohomology via continuous one-cochains with values in the same finite quotient. -/
def levelCocycleSetoid : Setoid (LevelCocycle ι i) where
  r c d := ∃ b : Gal(AlgebraicClosure F/F) → LevelPoints ι i (AlgebraicClosure F), Continuous b ∧
    ∀ σ τ, c.val (σ, τ) * b (σ * τ) = b σ * (σ • b τ) * d.val (σ, τ)
  iseqv := by
    refine ⟨fun c => ⟨fun _ => 1, continuous_const, fun σ τ => ?_⟩, ?_, ?_⟩
    · rw [smul_one, one_mul, one_mul, mul_one]
    · rintro c d ⟨b, hb, h⟩
      refine ⟨fun σ => (b σ)⁻¹, hb.inv, fun σ τ => ?_⟩
      change d.val (σ, τ) * (b (σ * τ))⁻¹ = (b σ)⁻¹ * (σ • (b τ)⁻¹) * c.val (σ, τ)
      apply mul_right_cancel (b := b (σ * τ))
      rw [smul_inv', ← mul_inv, inv_mul_cancel_right, mul_assoc, h, inv_mul_cancel_left]
    · rintro c d e ⟨b, hb, h⟩ ⟨a, ha, k⟩
      refine ⟨fun σ => b σ * a σ, hb.mul ha, fun σ τ => ?_⟩
      change c.val (σ, τ) * (b (σ * τ) * a (σ * τ)) =
        b σ * a σ * (σ • (b τ * a τ)) * e.val (σ, τ)
      rw [← mul_assoc, h, mul_assoc (b σ * _), k, smul_mul']
      ac_rfl

/-- Continuous degree-two cohomology of the finite band at `i`. -/
abbrev LevelH2 := Quotient (levelCocycleSetoid ι i)

variable {ι i} {j k : Index F}

namespace LevelCocycle

/-- Pass to the class of a continuous factor set. -/
def toClass (c : LevelCocycle ι i) : LevelH2 ι i := Quotient.mk _ c

theorem ext {c d : LevelCocycle ι i} (h : ∀ σ τ, c.val (σ, τ) = d.val (σ, τ)) : c = d := by
  apply Subtype.ext
  have e : c.val.toFun = d.val.toFun := funext fun g => h g.1 g.2
  cases c with | mk c hc =>
    cases d with | mk d hd =>
      cases c
      cases d
      cases e
      rfl

/-- Push forward a factor set to a lower level. -/
def down (h : i ≤ j) (c : LevelCocycle ι j) : LevelCocycle ι i :=
  ⟨{ toFun := fun g => transition ι _ h (c.val g)
     cocycle := fun σ τ υ => by
       have e := congrArg (transition ι _ h) (c.val.cocycle σ τ υ)
       rw [map_mul, map_mul, transition_smul] at e
       exact e
     normalized := by rw [c.val.normalized, map_one] },
    (show Continuous (transition ι (AlgebraicClosure F) h) from
      continuous_of_discreteTopology).comp c.property⟩

theorem down_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (c : LevelCocycle ι k) :
    (c.down h').down h = c.down h'' :=
  ext fun σ τ => transition_trans h h' h'' (c.val (σ, τ))

end LevelCocycle

/-- The transition between the continuous cohomology groups. -/
def LevelH2.down (h : i ≤ j) (ξ : LevelH2 ι j) : LevelH2 ι i :=
  Quotient.lift (fun c : LevelCocycle ι j => (c.down h).toClass) (by
    rintro c d ⟨b, hb, k⟩
    apply Quotient.sound
    refine ⟨fun σ => transition ι _ h (b σ),
      (show Continuous (transition ι (AlgebraicClosure F) h) from
        continuous_of_discreteTopology).comp hb, ?_⟩
    intro σ τ
    have e := congrArg (transition ι _ h) (k σ τ)
    simp only [map_mul, transition_smul] at e
    exact e) ξ

theorem LevelCocycle.down_toClass (h : i ≤ j) (c : LevelCocycle ι j) :
    c.toClass.down h = (c.down h).toClass := rfl

theorem LevelH2.down_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (ξ : LevelH2 ι k) :
    (ξ.down h').down h = ξ.down h'' := by
  induction ξ using Quotient.inductionOn with
  | _ c => exact congrArg LevelCocycle.toClass (c.down_trans h h' h'')

variable (i) in
/-- Project a continuous global factor set to the finite band at `i`. -/
def BandCocycle.finiteImage (c : BandCocycle ι) : LevelCocycle ι i :=
  ⟨{ toFun := fun g => proj ι i _ (c.val g)
     cocycle := fun σ τ υ => by
       have e := congrArg (proj ι i _) (c.val.cocycle σ τ υ)
       rw [map_mul, map_mul, proj_smul] at e
       exact e
     normalized := by rw [c.val.normalized, map_one] },
    (proj ι i _).continuous.comp c.property⟩

theorem BandCocycle.down_finiteImage (h : i ≤ j) (c : BandCocycle ι) :
    (c.finiteImage j).down h = c.finiteImage i :=
  LevelCocycle.ext fun σ τ => proj_transition h (c.val (σ, τ))

variable (i) in
/-- The finite image of a continuous class for the full band. -/
def BandH2.finiteImage (ξ : BandH2 ι) : LevelH2 ι i :=
  Quotient.lift (fun c : BandCocycle ι => (c.finiteImage i).toClass) (by
    rintro c d ⟨b, hb, k⟩
    apply Quotient.sound
    refine ⟨fun σ => proj ι i _ (b σ), (proj ι i _).continuous.comp hb, ?_⟩
    intro σ τ
    have e := congrArg (proj ι i _) (k σ τ)
    simp only [map_mul, proj_smul] at e
    exact e) ξ

theorem BandCocycle.finiteImage_toClass (i : Index F) (c : BandCocycle ι) :
    c.toClass.finiteImage i = (c.finiteImage i).toClass := rfl

theorem BandH2.down_finiteImage (h : i ≤ j) (ξ : BandH2 ι) :
    (ξ.finiteImage j).down h = ξ.finiteImage i := by
  induction ξ using Quotient.inductionOn with
  | _ c => exact congrArg LevelCocycle.toClass (c.down_finiteImage h)

/-- A compatible family of finite classes, using the successor arrows of the tower. -/
abbrev Tower.FiniteClasses (S : Tower F) (ι : PlaceEmbeddings F (AlgebraicClosure F)) :=
  {x : ∀ n, LevelH2 ι (S.stage n) // ∀ n, (x (n + 1)).down (S.mono (Nat.le_succ n)) = x n}

/-- Projection of a global class onto the inverse limit of finite cohomology. -/
def BandH2.finiteImages (S : Tower F) (ξ : BandH2 ι) : S.FiniteClasses ι :=
  ⟨fun n => ξ.finiteImage (S.stage n), fun n => ξ.down_finiteImage (S.mono (Nat.le_succ n))⟩

end Langlands.Endoscopy.Rigid.Global
