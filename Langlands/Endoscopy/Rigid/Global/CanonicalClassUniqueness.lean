import Langlands.Endoscopy.Rigid.Global.CanonicalClass
import Langlands.Endoscopy.Rigid.Global.LimOneComparison
import Langlands.Endoscopy.Rigid.GerbeUniquenessProof

/-! # Uniqueness from the degree-one comparison

The cochain argument for uniqueness in Kaletha, *Global rigid inner forms*,
Proposition 3.5.2. Equality is taken in the adelic quotient of the inverse
limit complex, so its witnessing cochain is compatible in the tower.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution LevelPoints AdelicComplex

universe u

private theorem crossed_div_of_change {G A : Type*} [Group G] [CommGroup A]
    [MulDistribMulAction G A] {x y : G × G → A} {a b : G → A}
    (ha : ∀ σ τ, x (σ, τ) * a (σ * τ) = a σ * (σ • a τ) * y (σ, τ))
    (hb : ∀ σ τ, x (σ, τ) * b (σ * τ) = b σ * (σ • b τ) * y (σ, τ)) (σ τ : G) :
    a (σ * τ) / b (σ * τ) = (a σ / b σ) * (σ • (a τ / b τ)) := by
  rw [smul_div', div_mul_div_comm]
  simpa only [mul_div_mul_left_eq_div, mul_div_mul_right_eq_div] using
    congrArg₂ (fun r s : A => r / s) (ha σ τ) (hb σ τ)

private theorem change_mul_crossed {G A : Type*} [Group G] [CommGroup A]
    [MulDistribMulAction G A] {x y : G × G → A} {b k : G → A}
    (hb : ∀ σ τ, x (σ, τ) * b (σ * τ) = b σ * (σ • b τ) * y (σ, τ))
    (hk : ∀ σ τ, k (σ * τ) = k σ * (σ • k τ)) (σ τ : G) :
    x (σ, τ) * (b (σ * τ) * k (σ * τ)) =
      (b σ * k σ) * (σ • (b τ * k τ)) * y (σ, τ) := by
  rw [← mul_assoc, hb, hk, smul_mul']
  ac_rfl

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F
local notation "F̄" => AlgebraicClosure F

/-- Compatible continuous one-cochains comparing the finite images give a
continuous one-cochain comparing the full global classes. -/
theorem BandCocycle.toClass_eq_of_stepChange {c d : BandCocycle ι}
    (b : ∀ n, Γ → LevelPoints ι (S.stage n) F̄) (hb : ∀ n, Continuous (b n))
    (hstep : ∀ n σ, transition ι F̄ (S.mono (Nat.le_succ n)) (b (n + 1) σ) = b n σ)
    (h : ∀ n σ τ, proj ι (S.stage n) F̄ (c.val (σ, τ)) * b n (σ * τ) =
      b n σ * (σ • b n τ) * proj ι (S.stage n) F̄ (d.val (σ, τ))) :
    c.toClass = d.toClass := by
  have hall (m n : ℕ) (hmn : m ≤ n) (σ : Γ) :
      transition ι F̄ (S.mono hmn) (b n σ) = b m σ := by
    induction hmn with
    | refl => exact transition_self _ _
    | @step n hmn ih =>
      rw [← transition_trans (S.mono hmn) (S.mono (Nat.le_succ n)), hstep, ih]
  let B (σ : Γ) : S.points ι F̄ := ⟨fun n => b n σ, fun m n hmn => hall m n hmn σ⟩
  let β (σ : Γ) := (S.restrict ι F̄).symm (B σ)
  have hβ (n : ℕ) (σ : Γ) : proj ι (S.stage n) F̄ (β σ) = b n σ :=
    congrArg (fun p : S.points ι F̄ => p.val n) ((S.restrict ι F̄).apply_symm_apply (B σ))
  apply Quotient.sound
  refine ⟨β, (S.restrict ι F̄).symm.continuous.comp ((continuous_pi hb).subtype_mk _), ?_⟩
  intro σ τ
  apply S.ext_points
  intro n
  simp only [map_mul, proj_smul, hβ]
  exact h n σ τ

private theorem solve_transition_mul (p : ∀ n, LevelPoints ι (S.stage n) F̄) :
    ∃ q : ∀ n, LevelPoints ι (S.stage n) F̄,
      ∀ n, transition ι F̄ (S.mono (Nat.le_succ n)) (q (n + 1)) = q n * p n := by
  choose r hr using fun n => (transition_surjective (ι := ι) (S.mono (Nat.le_succ n))).hasRightInverse
  let q : ∀ n, LevelPoints ι (S.stage n) F̄ := Nat.rec 1 (fun n a => r n (a * p n))
  exact ⟨q, fun n => hr n _⟩

set_option maxHeartbeats 1000000 in
/-- Injectivity of the degree-one comparison makes the finite and adelic
images jointly determine the global class. -/
theorem BandH2.eq_of_finiteImage_eq_of_adelicImage_eq (hinj : LimOneInjectivityStatement.{u})
    (hS : S.Admissible ι) {ξ η : BandH2 ι}
    (hfin : ∀ n, ξ.finiteImage (S.stage n) = η.finiteImage (S.stage n))
    (hadelic : ξ.adelicImage S = η.adelicImage S) : ξ = η := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep ξ
  obtain ⟨d, rfl⟩ := Quotient.exists_rep η
  have hex (n : ℕ) : ∃ b : Γ → LevelPoints ι (S.stage n) F̄, Continuous b ∧
      ∀ σ τ, proj ι (S.stage n) F̄ (c.val (σ, τ)) * b (σ * τ) =
        b σ * (σ • b τ) * proj ι (S.stage n) F̄ (d.val (σ, τ)) := Quotient.exact (hfin n)
  choose b hb h using hex
  obtain ⟨w⟩ := Cocycle.toClass_eq_iff.mp hadelic
  let φ (n : ℕ) := transition ι F̄ (S.mono (Nat.le_succ n))
  let δ (n : ℕ) (σ : Γ) := φ n (b (n + 1) σ) / b n σ
  have hdown (n : ℕ) (σ τ : Γ) :
      proj ι (S.stage n) F̄ (c.val (σ, τ)) * φ n (b (n + 1) (σ * τ)) =
        φ n (b (n + 1) σ) * (σ • φ n (b (n + 1) τ)) * proj ι (S.stage n) F̄ (d.val (σ, τ)) := by
    simpa only [φ, map_mul, transition_smul, proj_transition] using congrArg (φ n) (h (n + 1) σ τ)
  have hδ (n : ℕ) : Continuous (δ n) :=
    (continuous_of_discreteTopology.comp (hb (n + 1))).div' (hb n)
  have hδc (n : ℕ) (σ τ : Γ) : δ n (σ * τ) = δ n σ * (σ • δ n τ) :=
    crossed_div_of_change (x := fun g => proj ι (S.stage n) F̄ (c.val g))
      (y := fun g => proj ι (S.stage n) F̄ (d.val g))
      (a := fun σ => φ n (b (n + 1) σ)) (b := b n) (hdown n) (h n) σ τ
  have had (n : ℕ) (σ τ : Γ) :
      principalEmbed ι (S.stage n) (proj ι (S.stage n) F̄ (c.val (σ, τ))) * w.t n (σ * τ) =
        w.t n σ * (σ • w.t n τ) *
          principalEmbed ι (S.stage n) (proj ι (S.stage n) F̄ (d.val (σ, τ))) := w.first n σ τ
  have hbad (n : ℕ) (σ τ : Γ) := congrArg (principalEmbed ι (S.stage n)) (h n σ τ)
  let E (n : ℕ) : LevelOneCocycle ι (S.stage n) := {
    t := fun σ => w.t n σ / principalEmbed ι (S.stage n) (b n σ)
    u := w.u n
    continuous_t := (w.continuous_t n).div' (continuous_of_discreteTopology.comp (hb n))
    closed := fun σ τ => crossed_div_of_change
      (x := fun g => principalEmbed ι (S.stage n) (proj ι (S.stage n) F̄ (c.val g)))
      (y := fun g => principalEmbed ι (S.stage n) (proj ι (S.stage n) F̄ (d.val g)))
      (a := w.t n) (b := fun σ => principalEmbed ι (S.stage n) (b n σ)) (had n) (by
        intro σ τ
        simpa only [map_mul, principalEmbed_smul] using hbad n σ τ) σ τ
    compatible := fun σ => by
      rw [map_div, isogeny_principalEmbed, div_one]
      simpa only [ofBand, one_mul, mul_one] using w.second n σ }
  have hEt (n : ℕ) (σ : Γ) : (E n).t σ = principalEmbed ι _ (δ n σ) *
      ((E (n + 1)).down (S.mono (Nat.le_succ n))).t σ := by
    dsimp only [E, LevelOneCocycle.down, δ, φ]
    rw [map_div, map_div, downT_principalEmbed, w.down_t n (n + 1) (Nat.le_succ n) σ,
      div_mul_div_comm, mul_comm _ (w.t n σ), mul_div_mul_right_eq_div]
  have hEu (n : ℕ) : ((E (n + 1)).down (S.mono (Nat.le_succ n))).u = (E n).u :=
    w.down_u n (n + 1) (Nat.le_succ n)
  obtain ⟨z, p, hz, hzc, hp⟩ := hinj F ι S hS δ E hδ hδc hEt hEu
  obtain ⟨q, hq⟩ := solve_transition_mul p
  let k (n : ℕ) (σ : Γ) := z n σ * (σ • q n / q n)
  have hkc (n : ℕ) (σ τ : Γ) : k n (σ * τ) = k n σ * (σ • k n τ) := by
    dsimp only [k]
    rw [hzc, smul_mul', smul_div', ← mul_smul, mul_mul_mul_comm (z n σ), div_mul_div_comm,
      mul_comm (σ • q n) ((σ * τ) • q n), mul_div_mul_right_eq_div]
  have hk (n : ℕ) : Continuous (k n) :=
    (hz n).mul ((continuous_id.smul continuous_const).div' continuous_const)
  apply BandCocycle.toClass_eq_of_stepChange (fun n σ => b n σ * k n σ) (fun n => (hb n).mul (hk n))
  · intro n σ
    have e₁ : φ n (b (n + 1) σ) = δ n σ * b n σ := (div_mul_cancel _ _).symm
    have e₂ : δ n σ * (σ • p n / p n) * φ n (z (n + 1) σ) = z n σ := by
      calc
        _ = (δ n σ * (σ • p n)) * (φ n (z (n + 1) σ) / p n) := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ = _ := by
          rw [hp n σ, mul_assoc, ← mul_div_assoc (p n), mul_div_cancel_left, mul_assoc,
            inv_mul_cancel, mul_one]
    change φ n (b (n + 1) σ * k (n + 1) σ) = _
    dsimp only [k]
    rw [map_mul, map_mul, map_div, show φ n (σ • q (n + 1)) = σ • φ n (q (n + 1)) from
      transition_smul _ _ _, show φ n (q (n + 1)) = q n * p n from hq n, smul_mul',
      mul_div_mul_comm, e₁, ← e₂]
    ac_rfl
  · exact fun n σ τ => change_mul_crossed (x := fun g => proj ι (S.stage n) F̄ (c.val g))
      (y := fun g => proj ι (S.stage n) F̄ (d.val g)) (b := b n) (k := k n) (h n) (hkc n) σ τ

/-- The uniqueness part of Proposition 3.5.2, given the injectivity of the
degree-one comparison. -/
theorem BandH2.IsCanonical.unique_of_limOneInjectivity (hinj : LimOneInjectivityStatement.{u})
    (hS : S.Admissible ι) {ξ η : BandH2 ι} (hξ : ξ.IsCanonical S) (hη : η.IsCanonical S) :
    ξ = η := by
  obtain ⟨W, hW, hw⟩ := hη.adelic
  exact BandH2.eq_of_finiteImage_eq_of_adelicImage_eq hinj hS
    (fun n => hξ.finite.finiteImage_eq hη.finite hS (S.stage n))
    ((hξ.adelic.eq_adelic canonicalExtensionUniqueness hW).trans hw.symm)

/-- The conditional uniqueness assertion entering the proof of the canonical class. -/
def CanonicalClassUniquenessReduction : Prop :=
  LimOneInjectivityStatement.{u} →
    ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
      (S : Tower F), S.Admissible ι → ∀ ξ η : BandH2 ι, ξ.IsCanonical S → η.IsCanonical S → ξ = η

theorem canonicalClassUniquenessReduction : CanonicalClassUniquenessReduction.{u} := by
  intro hinj F _ _ ι S hS ξ η hξ hη
  exact hξ.unique_of_limOneInjectivity hinj hS hη

end Langlands.Endoscopy.Rigid.Global
