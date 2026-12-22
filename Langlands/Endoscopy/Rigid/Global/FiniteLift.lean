import Langlands.Endoscopy.Rigid.Global.FiniteClasses

/-! # Lifting compatible finite classes of the global band

A direct construction of lifts for the last arrow of Kaletha,
*Global rigid inner forms*, §3.5, opening exact sequence.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

namespace LevelCocycle

private theorem differential {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]
    (b : G → A) : groupCohomology.IsMulCocycle₂
      (fun g : G × G => b g.1 * (g.1 • b g.2) / b (g.1 * g.2)) := by
  intro σ τ υ
  dsimp only
  rw [smul_div', smul_mul', ← mul_smul, mul_assoc σ, ← mul_div_mul_comm, ← mul_div_mul_comm]
  apply (div_eq_div_iff_mul_eq_mul).mpr
  ac_rfl

/-- Change a continuous factor set by a continuous normalized coboundary. -/
def adjust (c : LevelCocycle ι i)
    (b : Gal(AlgebraicClosure F/F) → LevelPoints ι i (AlgebraicClosure F))
    (hb : Continuous b) (h1 : b 1 = 1) : LevelCocycle ι i :=
  ⟨{ toFun := fun g => b g.1 * (g.1 • b g.2) / b (g.1 * g.2) * c.val g
     cocycle := fun σ τ υ => by
       have e := differential b σ τ υ
       dsimp only at e
       rw [mul_mul_mul_comm, e, c.val.cocycle, smul_mul', mul_mul_mul_comm]
     normalized := by rw [one_mul, h1, smul_one, one_mul, div_one, c.val.normalized, one_mul] },
    (((hb.comp continuous_fst).mul (continuous_fst.smul (hb.comp continuous_snd))).div'
      (hb.comp (continuous_fst.mul continuous_snd))).mul c.property⟩

theorem adjust_toClass (c : LevelCocycle ι i)
    (b : Gal(AlgebraicClosure F/F) → LevelPoints ι i (AlgebraicClosure F))
    (hb : Continuous b) (h1 : b 1 = 1) : (c.adjust b hb h1).toClass = c.toClass := by
  apply Quotient.sound
  refine ⟨b, hb, fun σ τ => ?_⟩
  change b σ * (σ • b τ) / b (σ * τ) * c.val (σ, τ) * b (σ * τ) = _
  rw [mul_right_comm, div_mul_cancel]

/-- Lift a prescribed representative of the image class along a transition. -/
theorem lift_down (h : i ≤ j) (c : LevelCocycle ι i) (ξ : LevelH2 ι j)
    (he : ξ.down h = c.toClass) : ∃ d : LevelCocycle ι j, d.toClass = ξ ∧ d.down h = c := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep ξ
  change (d.down h).toClass = c.toClass at he
  obtain ⟨b, hb, k⟩ := Quotient.exact he.symm
  have hb1 : b 1 = 1 := by
    have e := k 1 1
    rw [c.val.normalized, (d.down h).val.normalized, one_mul, one_mul, one_smul, mul_one] at e
    exact (mul_left_cancel ((mul_one (b 1)).trans e)).symm
  obtain ⟨s, hs⟩ := (transition_surjective (ι := ι) h).hasRightInverse
  let a := fun σ => s (b σ) / s 1
  have ha : Continuous a :=
    ((show Continuous s from continuous_of_discreteTopology).comp hb).div' (continuous_const (y := s 1))
  have ha1 : a 1 = 1 := by simp only [a, hb1, div_self']
  have e (σ) : transition ι _ h (a σ) = b σ := by
    unfold a
    rw [map_div, hs _, hs _, div_one]
  refine ⟨d.adjust a ha ha1, d.adjust_toClass a ha ha1, ?_⟩
  apply ext
  intro σ τ
  change transition ι _ h (a σ * (σ • a τ) / a (σ * τ) * d.val (σ, τ)) = c.val (σ, τ)
  rw [map_mul, map_div, map_mul, transition_smul, e, e, e, div_mul_eq_mul_div]
  exact (div_eq_iff_eq_mul.mpr (k σ τ).symm)

end LevelCocycle

namespace Tower

variable {S : Tower F}

/-- The projections to an exhaustive tower jointly distinguish global points. -/
theorem ext_points (S : Tower F) {R : Type*} [CommRing R] {p q : P ι R}
    (h : ∀ n, proj ι (S.stage n) _ p = proj ι (S.stage n) _ q) : p = q :=
  (S.restrict ι R).injective (Subtype.ext (funext h))

namespace FiniteClasses

variable (x : S.FiniteClasses ι)

private def RepAt (n : ℕ) := {c : LevelCocycle ι (S.stage n) // c.toClass = x.val n}

private theorem next_exists (n : ℕ) (c : x.RepAt n) :
    ∃ d : x.RepAt (n + 1), d.val.down (S.mono (Nat.le_succ n)) = c.val := by
  obtain ⟨d, hd, e⟩ := c.val.lift_down (S.mono (Nat.le_succ n)) (x.val (n + 1))
    ((x.property n).trans c.property.symm)
  exact ⟨⟨d, hd⟩, e⟩

private def reps : ∀ n, x.RepAt n :=
  Nat.rec (motive := x.RepAt) ⟨(x.val 0).out, Quotient.out_eq _⟩
    (fun n c => (x.next_exists n c).choose)

/-- Recursively adjusted continuous representatives. -/
def representative (n : ℕ) : LevelCocycle ι (S.stage n) := (x.reps n).val

theorem representative_toClass (n : ℕ) : (x.representative n).toClass = x.val n :=
  (x.reps n).property

theorem representative_step (n : ℕ) :
    (x.representative (n + 1)).down (S.mono (Nat.le_succ n)) = x.representative n :=
  (x.next_exists n (x.reps n)).choose_spec

theorem representative_down {m n : ℕ} (h : m ≤ n) :
    (x.representative n).down (S.mono h) = x.representative m := by
  induction h with
  | refl => exact LevelCocycle.ext fun σ τ => transition_self _ ((x.representative m).val (σ, τ))
  | @step n h ih =>
    rw [← LevelCocycle.down_trans (S.mono h) (S.mono (Nat.le_succ n)) _, x.representative_step, ih]

private def values (g : Gal(AlgebraicClosure F/F) × Gal(AlgebraicClosure F/F)) :
    S.points ι (AlgebraicClosure F) :=
  ⟨fun n => (x.representative n).val g, fun m _ h =>
    congrArg (fun c : LevelCocycle ι (S.stage m) => c.val g) (x.representative_down h)⟩

private def assembled (g : Gal(AlgebraicClosure F/F) × Gal(AlgebraicClosure F/F)) :
    P ι (AlgebraicClosure F) := (S.restrict ι _).symm (x.values g)

private theorem assembled_proj (n : ℕ) (g) :
    proj ι (S.stage n) _ (x.assembled g) = (x.representative n).val g :=
  congrArg (fun p : S.points ι (AlgebraicClosure F) => p.val n)
    ((S.restrict ι _).apply_symm_apply (x.values g))

/-- A continuous global representative of the given family, depending on choices. -/
def liftCocycle : BandCocycle ι :=
  ⟨{ toFun := x.assembled
     cocycle := fun σ τ υ => by
       apply ext_points S
       intro n
       simp only [map_mul, proj_smul, assembled_proj]
       exact (x.representative n).val.cocycle σ τ υ
     normalized := by
       apply ext_points S
       intro n
       rw [assembled_proj, (x.representative n).val.normalized, map_one] },
    (S.restrict ι _).symm.continuous.comp
      ((continuous_pi fun n => (x.representative n).property).subtype_mk _)⟩

theorem finiteImage_liftCocycle (n : ℕ) :
    x.liftCocycle.finiteImage (S.stage n) = x.representative n :=
  LevelCocycle.ext fun σ τ => x.assembled_proj n (σ, τ)

/-- A section of the map to the limit of finite classes. -/
def lift : BandH2 ι := x.liftCocycle.toClass

theorem finiteImages_lift : x.lift.finiteImages S = x := by
  apply Subtype.ext
  funext n
  change (x.liftCocycle.finiteImage (S.stage n)).toClass = x.val n
  rw [finiteImage_liftCocycle, representative_toClass]

end FiniteClasses

end Tower

theorem BandH2.finiteImages_surjective (S : Tower F) :
    Function.Surjective (BandH2.finiteImages (ι := ι) S) :=
  fun x => ⟨x.lift, x.finiteImages_lift⟩

end Langlands.Endoscopy.Rigid.Global
