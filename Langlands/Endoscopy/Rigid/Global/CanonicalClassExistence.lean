import Langlands.Endoscopy.Rigid.Global.FiniteAdelicComparisonStatement
import Langlands.Endoscopy.Rigid.Global.CompatibleAdjustment
import Langlands.Endoscopy.Rigid.Global.LimOneComparison
import Langlands.Endoscopy.Rigid.Global.CanonicalClass
import Langlands.ClassFieldTheory.Global.RealFundamentalClassProof
import Langlands.Endoscopy.Rigid.CanonicalExtensionExistence

/-! # Correcting the adelic comparison along a tower

The surjectivity part of the derived-limit comparison allows one to
modify a global cocycle without changing any finite cohomology class.
This yields the existence part of Kaletha, Proposition 3.5.2, assuming
finite transition, finite adelic comparison and this surjectivity.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution AdelicComplex

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} {i : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "Ā" => GeometricAdeles F

namespace AdelicComplex

variable {c d : Cocycle ι S}

/-- Assemble changes whose two coordinates agree under consecutive transitions. -/
def Change.ofSteps (w : ∀ n, AdelicLevel.Change (c.atStage n) (d.atStage n))
    (ht : ∀ n σ, downT ι Ā (S.mono (Nat.le_succ n)) ((w (n + 1)).t σ) = (w n).t σ)
    (hu : ∀ n, downU ι Ā (S.mono (Nat.le_succ n)) (w (n + 1)).u = (w n).u) :
    Change c d where
  t n := (w n).t
  u n := (w n).u
  continuous_t n := (w n).continuous_t
  down_t m n h σ := by
    induction h with
    | refl => exact downT_self _ _ _ _
    | @step n h ih =>
      rw [← downT_trans ι Ā (S.mono h) (S.mono (Nat.le_succ n)) _, ht, ih]
  down_u m n h := by
    induction h with
    | refl => exact downU_self _ _ _ _
    | @step n h ih =>
      rw [← downU_trans ι Ā (S.mono h) (S.mono (Nat.le_succ n)) _, hu, ih]
  first n := (w n).first
  second n := (w n).second

/-- Send a change at a later stage to one between the specified earlier projections. -/
def Change.project {m n : ℕ} (h : m ≤ n) (w : AdelicLevel.Change (c.atStage n) (d.atStage n)) :
    AdelicLevel.Change (c.atStage m) (d.atStage m) where
  t σ := downT ι Ā (S.mono h) (w.t σ)
  u := downU ι Ā (S.mono h) w.u
  continuous_t := continuous_of_discreteTopology.comp w.continuous_t
  first σ τ := by
    simpa only [Cocycle.atStage, map_mul, downT_smul, c.down_a m n h, d.down_a m n h] using
      congrArg (downT ι Ā (S.mono h)) (w.first σ τ)
  second σ := by
    simpa only [Cocycle.atStage, map_mul, downU_smul, downU_isogeny, c.down_b m n h,
      d.down_b m n h] using
      congrArg (downU ι Ā (S.mono h)) (w.second σ)

end AdelicComplex

namespace AdelicLevel.Change

private theorem ratio_eq {G : Type*} [CommGroup G] {x y a b r a' b' r' : G}
    (h : x * r = a * b * y) (h' : x * r' = a' * b' * y) :
    r / r' = a / a' * (b / b') := by
  have e := congrArg₂ (· / ·) h h'
  rwa [mul_div_mul_left_eq_div, mul_div_mul_right_eq_div, ← div_mul_div_comm] at e

/-- The ratio of any two changes with the same endpoints is a total one-cocycle. -/
def ratio {c d : AdelicLevel.Cocycle ι i} (w v : AdelicLevel.Change c d) : LevelOneCocycle ι i where
  t σ := w.t σ / v.t σ
  u := w.u / v.u
  continuous_t := w.continuous_t.div' v.continuous_t
  closed σ τ := by
    rw [smul_div']
    exact ratio_eq (w.first σ τ) (v.first σ τ)
  compatible σ := by
    rw [smul_div', map_div]
    exact ratio_eq (w.second σ) (v.second σ)

private theorem divide_eq {G : Type*} [CommGroup G] {x y a b r a' b' r' : G}
    (h : x * r = a * b * y) (h' : r' = a' * b') :
    x * (r / r') = a / a' * (b / b') * y := by
  rw [← mul_div_assoc, h, h', div_mul_div_comm, div_mul_eq_mul_div]

/-- Divide a comparison by a total one-cocycle. -/
def divide {c d : AdelicLevel.Cocycle ι i} (w : AdelicLevel.Change c d)
    (E : LevelOneCocycle ι i) : AdelicLevel.Change c d where
  t σ := w.t σ / E.t σ
  u := w.u / E.u
  continuous_t := w.continuous_t.div' E.continuous_t
  first σ τ := by
    rw [smul_div']
    exact divide_eq (w.first σ τ) (E.closed σ τ)
  second σ := by
    rw [smul_div', map_div]
    exact divide_eq (w.second σ) (E.compatible σ)

/-- The principal image of a change of representative, with explicit coordinates. -/
def ofAdjustment {c c' : LevelCocycle ι i} (b : Γ → LevelPoints ι i K)
    (hb : Continuous b) (hb1 : b 1 = 1) (he : c' = c.adjust b hb hb1) :
    AdelicLevel.Change (ofGlobal c') (ofGlobal c) where
  t σ := principalEmbed ι i (b σ)
  u := 1
  continuous_t := continuous_of_discreteTopology.comp hb
  first σ τ := by
    subst c'
    change principalEmbed ι i (b σ * (σ • b τ) / b (σ * τ) * c.val (σ, τ)) *
      principalEmbed ι i (b (σ * τ)) = _
    rw [map_mul, map_div, map_mul, principalEmbed_smul, mul_right_comm,
      div_mul_cancel]
    rfl
  second σ := by
    simp only [ofGlobal, isogeny_principalEmbed, smul_one, one_mul]

end AdelicLevel.Change

namespace BandCocycle

private theorem step_t {G : Type*} [CommGroup G] {w v z e f : G} (b : G)
    (h : w / v = z * e / f) : z * b * v / f = b * w / e := by
  rw [div_eq_div_iff_mul_eq_mul] at h ⊢
  calc
    _ = b * (z * e * v) := by ac_rfl
    _ = _ := by rw [← h, mul_assoc]

private theorem step_u {G : Type*} [CommGroup G] {w v e f : G}
    (h : w / v = e / f) : v / f = w / e := by
  rw [div_eq_div_iff_mul_eq_mul] at h ⊢
  exact (mul_comm _ _).trans h.symm

/-- Lift a levelwise adelic comparison to an equality in the inverse-limit
quotient, allowing a change of global class invisible at every finite index. -/
theorem exists_adjust_adelic (hs : LimOneSurjectivityStatement.{u}) (hS : S.Admissible ι)
    (c : BandCocycle ι) (d : AdelicComplex.Cocycle ι S)
    (he : ∀ n, (c.toClass.adelicImage S).atStage n = d.toClass.atStage n) :
    ∃ c' : BandCocycle ι, (∀ i, c'.toClass.finiteImage i = c.toClass.finiteImage i) ∧
      c'.toClass.adelicImage S = d.toClass := by
  let a := ofBand S c.adelize
  have hw (n : ℕ) : Nonempty (AdelicLevel.Change (a.atStage n) (d.atStage n)) :=
    AdelicLevel.Cocycle.toClass_eq_iff.mp (he n)
  let w := fun n => Classical.choice (hw n)
  let L := fun n => (w n).ratio (Change.project (Nat.le_succ n) (w (n + 1)))
  obtain ⟨z, E, hc, hz, hT, hU⟩ := hs F ι S hS L
  obtain ⟨b, hb, hb1, c', hstep, hadj⟩ := exists_adjust_of_cocycle_defect S c z hc hz
  refine ⟨c', ?_, ?_⟩
  · intro i
    obtain ⟨n, hn⟩ := S.covers i
    rw [← c'.toClass.down_finiteImage hn, ← c.toClass.down_finiteImage hn,
      finiteImage_toClass, finiteImage_toClass, hadj, LevelCocycle.adjust_toClass]
  · let w' : ∀ n, AdelicLevel.Change ((ofBand S c'.adelize).atStage n) (d.atStage n) :=
      fun n => ((AdelicLevel.Change.ofAdjustment (b n) (hb n) (hb1 n) (hadj n)).trans
        (w n)).divide (E n)
    apply AdelicComplex.Cocycle.toClass_eq_iff.mpr
    refine ⟨Change.ofSteps w' ?_ ?_⟩
    · intro n σ
      simp only [w', AdelicLevel.Change.divide, AdelicLevel.Change.trans,
        AdelicLevel.Change.ofAdjustment, map_div, map_mul, downT_principalEmbed, hstep]
      exact step_t _ (hT n σ)
    · intro n
      simp only [w', AdelicLevel.Change.divide, AdelicLevel.Change.trans,
        AdelicLevel.Change.ofAdjustment, one_mul, map_div]
      exact step_u (hU n)

end BandCocycle

/-- The existence direction of the global canonical class construction
assuming transition, finite adelic comparison and derived-limit surjectivity. -/
theorem Tower.exists_canonical_of_comparison (ht : FiniteTransitionStatement.{u})
    (hf : FiniteAdelicComparisonStatement.{u}) (hs : LimOneSurjectivityStatement.{u})
    (hS : S.Admissible ι) : ∃ ξ : BandH2 ι, ξ.IsCanonical S := by
  obtain ⟨ξ, hξ⟩ := Tower.exists_finiteCondition_of_real ht hS
    ClassFieldTheory.Global.realFundamentalClassStatement
  obtain ⟨W, hW⟩ := LocalExtensions.exists_canonical F canonicalExtensionExistence
  induction ξ using Quotient.inductionOn with
  | _ c =>
    let d := ofBand S (AdelicShapiro.cocycle (decompositionSection ι)
      (LocalExtensions.representatives W))
    have he (n : ℕ) : (c.toClass.adelicImage S).atStage n = d.toClass.atStage n := by
      change _ = (W.adelic ι S).atStage n
      rw [BandH2.adelicImage_atStage, LocalExtensions.adelic_atStage]
      exact hf F ι _ (hS n) _ (hξ _ (hS n)) W hW
    obtain ⟨c', hfinite, hadelic⟩ := c.exists_adjust_adelic hs hS d he
    refine ⟨c'.toClass, ⟨?_, W, hW, hadelic⟩⟩
    intro i hi
    rw [hfinite]
    exact hξ i hi

end Langlands.Endoscopy.Rigid.Global
