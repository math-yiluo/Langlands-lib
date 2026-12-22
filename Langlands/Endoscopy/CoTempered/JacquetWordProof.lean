import Langlands.Endoscopy.CoTempered.JacquetWord
import Langlands.Representation.Category.SubquotientLengthTwo

/-! # Extraction of a specified irreducible tail along an ordered GL word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Classification.LeftCuspidalDerivative Langlands.MoeglinWaldspurger.Derivation
open SmoothRep Langlands.Endoscopy.Classification ECR ECR.NegativeExtraction MixedEndpoint MixedTail
universe u v w
namespace JacquetWord
variable {U : Type w}

/-- A nonzero coefficient at `z` lets the singleton at `z` be split off `v`, so a
nonzero coefficient of `P (atom z)` persists in `P v`. -/
private theorem follow {P : Module.End ℕ (U →₀ ℕ)} {v : U →₀ ℕ} {z t : U}
    (hv : v z ≠ 0) (h : P (atom z) t ≠ 0) : P v t ≠ 0 := by
  have hle : atom z ≤ v := by
    intro j
    by_cases hj : z = j
    · subst j
      rw [atom,Finsupp.single_eq_same]
      omega
    · simp [atom,hj]
  obtain ⟨w,hw⟩ := exists_add_of_le hle
  rw [hw,map_add,Finsupp.add_apply]
  omega

/-- `rise N d (s+1)` applies the operator at length `d+2` first and then the
shorter rise starting at `d+2`. -/
private theorem rise_first (N : ℕ → Module.End ℕ (U →₀ ℕ)) (d s : ℕ) :
    rise N d (s+1) = rise N (d+2) s * N (d+2) := by
  induction s with
  | zero => simp [rise]
  | succ s ih =>
    rw [rise,ih,rise,mul_assoc,show d+2*(s+1+1) = d+2+2*(s+1) by omega]

/-- Aubert exchange at the lengths from `d` to `d+2s` of the parity of `d` gives
it for the rise, which uses the lengths `d+2, …, d+2s`. -/
private theorem exchange {N J : ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U} (d s : ℕ)
    (h : ∀ e, d ≤ e → e ≤ d+2*s → e % 2 = d % 2 → AubertDerivative A (N e) (J e)) :
    AubertDerivative A (rise N d s) (rise J d s) := by
  induction s with
  | zero => intro v; rfl
  | succ s ih =>
    rw [rise,rise]
    exact (ih (fun e he he' hp => h e he (by omega) hp)).comp (h _ (by omega) le_rfl (by omega))

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
  {ρ : T.CuspidalDatum.{max u v,u}} {x : ℝ}
  {G : ℕ → LocalGroup.{u}} [∀ n, NonarchimedeanGroup (G n).X]
  {L : Line F T ρ x G U} {b : ℕ} {N : ℕ → Module.End ℕ (U →₀ ℕ)} {allowed : ℕ → Prop}
  {n : ℕ} {D : GLObject.{u,v} F T n}

/-- The product of the higher factors with `D` has finite length. -/
private theorem higher_finite (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (z : ℤ) (s : ℕ)
    (hD : letI := T.topology; D.HasFiniteLength) :
    letI := T.topology; (higher F T ρ x D z s).HasFiniteLength := by
  let := T.topology
  induction s generalizing z with
  | zero => exact hD
  | succ s ih => exact powerProduct_hasFiniteLength (cuspRep F T ρ x (z-1)) 1 (ih (z-1))

/-- An irreducible embedded in the induction of the higher factors reaches the
irreducible tail along `rise`, with the starting length and offset varying. -/
private theorem extract (reads : L.Reads b N allowed)
    (hD : letI := T.topology; D.HasFiniteLength) (hτ : (L.induce n D).IsIrreducible)
    (d s : ℕ) (z : ℤ) (hd : 2 ≤ d) (hx : 2 * (x + (z : ℝ)) + (d : ℝ) = 1)
    (ha : ∀ e, d ≤ e → e ≤ d+2*s → e % 2 = d % 2 → allowed e)
    (hn : powerRank ρ.rank s n ≤ b) (π : GroupObject.{u,v} G (powerRank ρ.rank s n))
    (hπ : π.IsIrreducible) (hs : IsSubrepresentation π (L.induce _ (higher F T ρ x D z s))) :
    rise N d s (atom (L.name _ (irreducibleIsoClass π hπ))) (L.name n (irreducibleIsoClass _ hτ)) ≠ 0 := by
  induction s generalizing d z with
  | zero =>
    change GroupObject.{u,v} G n at π
    change π.IsIrreducible at hπ
    change IsSubrepresentation π (L.induce n D) at hs
    have he := (irreducibleIsoClass_eq_iff hπ hτ).mpr
      (nonempty_iso_of_isSubquotient_of_isIrreducible hτ hπ hs.isSubquotient)
    change atom (L.name n (irreducibleIsoClass π hπ)) (L.name n (irreducibleIsoClass _ hτ)) ≠ 0
    rw [he,atom,Finsupp.single_eq_same]
    exact one_ne_zero
  | succ s ih =>
    have hz : 2 * (x + ((z-1 : ℤ) : ℝ)) + ((d+2 : ℕ) : ℝ) = 1 := by
      push_cast
      linarith
    obtain ⟨C,hC,hsub,hpos⟩ := reads.power (ha (d+2) (by omega) (by omega) (by omega))
      (by omega) hz (higher F T ρ x D (z-1) s) (higher_finite ρ x _ _ hD) 1 hn π hπ hs
    rw [pow_one] at hpos
    rw [rise_first,Module.End.mul_apply]
    exact follow hpos (ih (d+2) (z-1) (by omega) hz
      (fun e he hu hp => ha e (by omega) (by omega) (by omega))
      ((Nat.le_add_left _ ρ.rank).trans hn) C hC hsub)

end JacquetWord
open JacquetWord

/-- Successive applications of normalized Frobenius reciprocity retain the
embedding through the unused factors, reaching the specified irreducible. -/
theorem jacquetWord : JacquetWordStatement.{u,v,w} := by
  intro p _ F T ρ x U G _ L b N d k s z n D π hπ hτ hd hx hb hD reads hs
  obtain ⟨C,hC,hsub,hpos⟩ := reads.power (e := d) ⟨le_rfl,by omega,rfl⟩ hd hx
    (higher F T ρ x D z s) (higher_finite ρ x _ _ hD) k hb π hπ hs
  have hn : powerRank ρ.rank s n ≤ b := by rw [powerRank_eq ρ.rank k] at hb; omega
  have h := extract reads hD hτ d s z hd hx (fun _ hl hu hp => ⟨hl,hu,hp⟩) hn C hC hsub
  have neg := follow hpos h
  refine ⟨neg,?_⟩
  intro A J H
  have hpow : AubertDerivative A (N d ^ k) (J d ^ k) := (H d le_rfl (by omega) rfl).power k
  have hword : AubertDerivative A (applyWord N d k s) (applyWord J d k s) :=
    hpow.comp (exchange d s H)
  let a := L.name _ (irreducibleIsoClass π hπ)
  let t := L.name n (irreducibleIsoClass _ hτ)
  have e := congrArg (fun v : U →₀ ℕ => v (A t)) (hword (atom a))
  simp only [aubertAction_apply,atom,aubertAction_single] at e
  exact e ▸ (show applyWord N d k s (atom a) t ≠ 0 from neg)

end Langlands.Endoscopy.CoTempered
