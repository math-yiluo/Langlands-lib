import Langlands.Endoscopy.Weighted.GenericGrid
import Langlands.Endoscopy.Weighted.PolynomialJet

/-! # Uniform transversality on finite subfield grids -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.PolynomialJet

open MvPolynomial GridSpecialization

universe u r v w a b c e

variable {ι : Type v} {ξ : Type w} {σ : Type a} {τ : Type e} [Fintype ι] [Fintype τ]
  {K : Type u} [Field K] {k : Type r} [Field k] [Algebra k K]
  (P : PolynomialJet τ (ξ ⊕ ι) K) (g : σ → MvPolynomial (ξ ⊕ ι) K)
  (u₀ B : MvPolynomial (ξ ⊕ ι) K)

/-- On the chart cut out by `g` where `u₀` is nonzero, require independent
value rows at the zeros of `B` and independent first-jet rows elsewhere. -/
def FullRank (k : Type r) [Field k] [Algebra k K] : Prop :=
  ∀ (Ω : Type c) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (Y : ι → Ω) (z : ξ → Ω),
    let y := Sum.elim z Y
    (∀ i, aeval y (g i) = 0) → aeval y u₀ ≠ 0 →
    (aeval y B = 0 → GenericAffine k ∅ Y (fun i => aeval y (P.value i))) ∧
    (aeval y B ≠ 0 → ∃ t : Ω, GenericAffine k {t} Y
      (Sum.elim (fun i => aeval y (P.velocity i)) (fun i => aeval y (P.value i))))

/-- All zeros on the indicated open chart avoid `B = 0` and have nonzero direction. -/
def Transverse (f : MvPolynomial τ k) {Ω : Type*} [Field Ω] [Algebra K Ω] (Y : ι → Ω) : Prop :=
  ∀ z : ξ → Ω, let y := Sum.elim z Y
    (∀ i, aeval y (g i) = 0) → aeval y u₀ ≠ 0 → aeval y (aeval P.value f) = 0 →
    aeval y B ≠ 0 ∧ aeval y (P.direction f) ≠ 0

private def equations (f : MvPolynomial τ k) : Option (Option σ) → MvPolynomial (ξ ⊕ ι) K
  | none => aeval P.value f
  | some none => B * P.direction f
  | some (some i) => g i

omit [Fintype ι] in
private theorem transverse_iff (f : MvPolynomial τ k) {Ω : Type*} [Field Ω] [Algebra K Ω]
    (Y : ι → Ω) : P.Transverse g u₀ B f Y ↔ Avoids (P.equations g B f) u₀ Y := by
  constructor
  · intro h z hz
    by_contra hn
    obtain ⟨hb, hd⟩ := h z (fun i => hz (some (some i))) hn (hz none)
    exact mul_ne_zero hb hd ((map_mul (aeval (Sum.elim z Y)) B _).symm.trans (hz (some none)))
  · intro h z y hg hu hf
    apply mul_ne_zero_iff.mp
    intro hm
    apply hu
    apply h z
    rintro (_ | (_ | i))
    · exact hf
    · rw [equations, map_mul]
      exact hm
    · exact hg i

omit [Fintype ι] in
private theorem equations_degree {f : MvPolynomial τ k} {d : ℕ}
    (hp : P.Bounded d) (hg : ∀ i, (g i).totalDegree ≤ d) (hb : B.totalDegree ≤ d)
    (hf : f.totalDegree ≤ d) (i : Option (Option σ)) :
    (P.equations g B f i).totalDegree ≤ d * d + d + d := by
  rcases i with _ | (_ | i)
  · exact (degree_substitution _ hp.1 f).trans ((Nat.mul_le_mul_right _ hf).trans (by omega))
  · apply (totalDegree_mul B (P.direction f)).trans
    have := P.degree_direction f hp
    have := Nat.mul_le_mul_right d hf
    omega
  · exact (hg i).trans (by omega)

private theorem test [Algebra.IsAlgebraic k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {f : MvPolynomial τ k} (hf : Squarefree f)
    (hr : FullRank.{u,r,v,w,a,c,e} P g u₀ B k) :
    BasisAvoids.{v,w,a,c,u} (P.equations g B f) u₀ := by
  intro Ω _ _ Y hY
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← P.transverse_iff]
  intro z y hg hu hz
  obtain ⟨h₁, h₂⟩ := hr Ω Y z hg hu
  have hb : aeval (Sum.elim z Y) B ≠ 0 := fun h => P.avoids_fixed hY hf.ne_zero (h₁ h) hz
  obtain ⟨t, ht⟩ := h₂ hb
  exact ⟨hb, P.simple_moving hY p hf ht hz⟩

/-- One uniform bound for choosing parameters in the small field, even if
the chart and the value and velocity polynomials use a larger field. -/
theorem exists_transverse (ι : Type v) (ξ : Type w) (σ : Type a) [Fintype ι] [Finite ξ] [Finite σ]
    (d : ℕ) : ∃ q : ℕ, ∀ {k : Type r} [Field k] [Finite k] {K : Type u} [Field K] [Finite K]
      [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p], q < Nat.card k →
      ∀ {τ : Type e} [Fintype τ] (P : PolynomialJet τ (ξ ⊕ ι) K)
        (g : σ → MvPolynomial (ξ ⊕ ι) K) (u₀ B : MvPolynomial (ξ ⊕ ι) K)
        (f : MvPolynomial τ k), P.Bounded d → (∀ i, (g i).totalDegree ≤ d) →
        u₀.totalDegree ≤ d → B.totalDegree ≤ d → f.totalDegree ≤ d → Squarefree f →
        FullRank.{u,r,v,w,a,max a v w,e} P g u₀ B k →
        ∃ y : ι → k, ∀ (Ω : Type b) [Field Ω] [Algebra K Ω],
          P.Transverse g u₀ B f (algebraMap K Ω ∘ algebraMap k K ∘ y) := by
  classical
  obtain ⟨q, hq⟩ := bounded_basis.{u,v,w,a,b} ι ξ (Option (Option σ)) (d * d + d + d)
  refine ⟨q, ?_⟩
  intro k _ _ K _ _ _ p _ _ _ hsize τ _ P g u₀ B f hp hg hu hb hd hf hr
  let _ := Fintype.ofFinite k
  let T := Finset.univ.image (algebraMap k K)
  have hT : q < T.card := by
    rw [show T.card = Nat.card k by
      rw [Finset.card_image_of_injective _ (algebraMap k K).injective, Finset.card_univ,
        Nat.card_eq_fintype_card]]
    exact hsize
  obtain ⟨x, hx, h⟩ := hq T hT _ u₀ (P.equations_degree g B hp hg hb hd)
    (hu.trans (by omega)) (P.test g u₀ B p hf hr)
  choose y _ hy using fun i => Finset.mem_image.mp (hx i)
  refine ⟨y, ?_⟩
  intro Ω _ _
  rw [transverse_iff, show algebraMap k K ∘ y = x from funext hy]
  exact h Ω

end Langlands.Endoscopy.Weighted.PolynomialJet
