import Langlands.Endoscopy.Rigid.Global.FiniteLift

/-! # Compatible changes of finite global cocycles

The cochain construction behind the left term in the opening exact
sequence of Kaletha, *Global rigid inner forms*, §3.5. A prescribed
sequence of crossed homomorphisms is the defect of a sequence of normalized
one-cochains. Their coboundaries nevertheless give a compatible adjustment
of a continuous global two-cocycle.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} (S : Tower F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "Pₙ" n => LevelPoints ι (S.stage n) K
local notation "πₙ" n => transition ι K (S.mono (Nat.le_succ n))

namespace Tower

/-- A prescribed defect between successive stages can be realized by normalized
continuous cochains, since the point transitions are onto. -/
theorem exists_cochains_of_defect (z : ∀ n, Γ → Pₙ n) (hc : ∀ n, Continuous (z n))
    (h1 : ∀ n, z n 1 = 1) :
    ∃ b : ∀ n, Γ → Pₙ n, (∀ n, Continuous (b n)) ∧ (∀ n, b n 1 = 1) ∧
      ∀ n σ, (πₙ n) (b (n + 1) σ) = z n σ * b n σ := by
  choose r hr using fun n => (transition_surjective (ι := ι) (S.mono (Nat.le_succ n))).hasRightInverse
  let b : ∀ n, Γ → Pₙ n :=
    Nat.rec (motive := fun n => Γ → Pₙ n) (fun _ => 1) (fun n d σ => r n (z n σ * d σ) / r n 1)
  refine ⟨b, ?_, ?_, fun n σ => ?_⟩
  · intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      exact ((continuous_of_discreteTopology (f := r n)).comp ((hc n).mul ih)).div'
        continuous_const
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change r n (z n 1 * b n 1) / r n 1 = 1
      rw [h1, ih, one_mul, div_self']
  · change (πₙ n) (r n (z n σ * b n σ) / r n 1) = _
    rw [map_div, hr n, hr n, div_one]

variable (d : ∀ n, LevelCocycle ι (S.stage n))
  (hstep : ∀ n, (d (n + 1)).down (S.mono (Nat.le_succ n)) = d n)

include hstep in
private theorem down_of_steps {m n : ℕ} (h : m ≤ n) : (d n).down (S.mono h) = d m := by
  induction h with
  | refl => exact LevelCocycle.ext fun σ τ => transition_self _ ((d m).val (σ, τ))
  | @step n h ih => rw [← LevelCocycle.down_trans (S.mono h) (S.mono (Nat.le_succ n)), hstep, ih]

private def compatibleValues (g : Γ × Γ) : S.points ι K :=
  ⟨fun n => (d n).val g, fun _ _ h =>
    congrArg (fun c : LevelCocycle ι _ => c.val g) (S.down_of_steps d hstep h)⟩

private def assembleValues (g : Γ × Γ) : P ι K :=
  (S.restrict ι K).symm (S.compatibleValues d hstep g)

private theorem proj_assembleValues (n : ℕ) (g : Γ × Γ) :
    proj ι (S.stage n) K (S.assembleValues d hstep g) = (d n).val g :=
  congrArg (fun p : S.points ι K => p.val n)
    ((S.restrict ι K).apply_symm_apply (S.compatibleValues d hstep g))

/-- A family of compatible continuous normalized two-cocycles assembles
into one continuous normalized two-cocycle of the full band. -/
def assembleCocycle : BandCocycle ι :=
  ⟨{ toFun := S.assembleValues d hstep
     cocycle := fun σ τ υ => by
       apply S.ext_points
       intro n
       simp only [map_mul, proj_smul, proj_assembleValues]
       exact (d n).val.cocycle σ τ υ
     normalized := by
       apply S.ext_points
       intro n
       rw [proj_assembleValues, (d n).val.normalized, map_one] },
    (S.restrict ι K).symm.continuous.comp
      ((continuous_pi fun n => (d n).property).subtype_mk _)⟩

theorem finiteImage_assembleCocycle (n : ℕ) :
    (S.assembleCocycle d hstep).finiteImage (S.stage n) = d n :=
  LevelCocycle.ext fun σ τ => S.proj_assembleValues d hstep n (σ, τ)

end Tower

private theorem delta_mul_crossed {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]
    (z b : G → A) (σ τ : G) (h : z (σ * τ) = z σ * (σ • z τ)) :
    (z σ * b σ) * (σ • (z τ * b τ)) / (z (σ * τ) * b (σ * τ)) =
      b σ * (σ • b τ) / b (σ * τ) := by
  rw [smul_mul', h, show z σ * b σ * ((σ • z τ) * (σ • b τ)) =
    (z σ * (σ • z τ)) * (b σ * (σ • b τ)) from by ac_rfl, mul_div_mul_left_eq_div]

namespace BandCocycle

/-- Alter a continuous cocycle by a family of finite coboundaries whose
cochains have the given crossed-homomorphism defects. The resulting
continuous cocycle has the same finite classes, but no global coboundary
comparison with the original cocycle is asserted. -/
theorem exists_adjust_of_cocycle_defect (c : BandCocycle ι) (z : ∀ n, Γ → Pₙ n)
    (hc : ∀ n, Continuous (z n))
    (hz : ∀ n σ τ, z n (σ * τ) = z n σ * (σ • z n τ)) :
    ∃ (b : ∀ n, Γ → Pₙ n) (hb : ∀ n, Continuous (b n)) (hb1 : ∀ n, b n 1 = 1)
      (c' : BandCocycle ι), (∀ n σ, (πₙ n) (b (n + 1) σ) = z n σ * b n σ) ∧
      ∀ n, c'.finiteImage (S.stage n) = (c.finiteImage (S.stage n)).adjust (b n) (hb n) (hb1 n) := by
  have hz1 (n : ℕ) : z n 1 = 1 := by
    have e := hz n 1 1
    rw [mul_one, one_smul] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  obtain ⟨b, hb, hb1, hstep⟩ := S.exists_cochains_of_defect z hc hz1
  let d n := (c.finiteImage (S.stage n)).adjust (b n) (hb n) (hb1 n)
  have he (n : ℕ) : (d (n + 1)).down (S.mono (Nat.le_succ n)) = d n := by
    apply LevelCocycle.ext
    intro σ τ
    change (πₙ n) (b (n + 1) σ * (σ • b (n + 1) τ) / b (n + 1) (σ * τ) *
        proj ι (S.stage (n + 1)) K (c.val (σ, τ))) =
      b n σ * (σ • b n τ) / b n (σ * τ) * proj ι (S.stage n) K (c.val (σ, τ))
    simp only [map_mul, map_div, transition_smul, hstep, proj_transition, delta_mul_crossed _ _ _ _ (hz n σ τ)]
  exact ⟨b, hb, hb1, S.assembleCocycle d he, hstep, S.finiteImage_assembleCocycle d he⟩

end BandCocycle

end Langlands.Endoscopy.Rigid.Global
