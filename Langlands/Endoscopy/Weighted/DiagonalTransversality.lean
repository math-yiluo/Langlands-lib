import Langlands.Endoscopy.Weighted.DiagonalVariation
import Langlands.Endoscopy.Weighted.DiagonalPerturbation
import Langlands.Endoscopy.Weighted.DiagonalSimple

/-! # Choosing diagonal sections with only simple intersections -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates MvPolynomial

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u b
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) {ι τ : Type*}

/-- On the first chart choose representatives whose substitution in `f`
has simple intersections away from the marked fibres. -/
def SimpleSections (x : τ → P.Pair) (f : MvPolynomial τ k) : Prop :=
  ∃ F : τ → MvPolynomial (Option Gal(K/k)) K,
    (∀ i, Ideal.Quotient.mk ((P.chart true).relations n) (F i) = P.firstMap (x i)) ∧
    DiagonalChart.Simple.{u,u,b} (P.chart true) n (aeval F f)

private theorem models_of_bounded {x : τ → P.Pair} {c : ι → τ → P.Pair} {m : τ → ℕ} {d : ℕ}
    (hx : ∀ i, x i ∈ P.boundedSections (m i))
    (hc : ∀ j i, c j i ∈ P.boundedSections (m i)) (hd : ∀ i, m i ≤ d) :
    ∃ A, P.Models A x c ∧ A.Bounded d := by
  have rep (i : τ) (a : P.Pair) (ha : a ∈ P.boundedSections (m i)) :
      ∃ p : MvPolynomial (Option Gal(K/k)) K, p.totalDegree ≤ d ∧
        Ideal.Quotient.mk ((P.chart true).relations n) p = P.firstMap a := by
    obtain ⟨p, hp, he⟩ := Piece.representative (P := P) (s := true) (r := false)
      (x := a.1.val) (y := a.2.val) (m := m i) ha
    exact ⟨p, hp.trans (hd i), he⟩
  choose a da ha using fun i => rep i _ (hx i)
  choose b db hb using fun i j => rep i _ (hc j i)
  exact ⟨⟨a, b⟩, ⟨ha, hb⟩, da, db⟩

variable {ρ U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ρ U V}
    [Module.Free ℤ U] [Module.Finite ℤ U]
local notation "I" => Fin (Module.finrank ℤ U)

section
variable [NeZero n] [Fintype (rootsOfUnity n K)] (b₀ : Module.Basis ι k K)
  (N m : ℕ) (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut)
  {x : Fin (Module.finrank ℤ U) → P.Pair}
local notation "J" => I × ι × Fin n

private theorem rank_of_models [Fintype ι] {A : AffineFamily I (Option Gal(K/k)) J K}
    (hA : P.Models A x (P.variation b₀ N m T δ)) (hd : 1 < Module.finrank k K)
    (L : Type*) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (z : Option Gal(K/k) → L) (hz : ∀ i, aeval z ((P.chart true).equation n i) = 0)
    (ht : z none ≠ 0) : LinearIndependent L (fun i j => aeval z (A.coeff i j)) := by
  let g : P.Patch true →ₐ[K] L := Ideal.Quotient.liftₐ _ (aeval z) (by
    change (P.chart true).relations n ≤ RingHom.ker (aeval (R := K) z).toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hz i)
  have hg : g ((P.chart true).t n) ≠ 0 := by
    change aeval (R := K) z (X none) ≠ 0
    rwa [aeval_X]
  have he (i : I) (j : J) : aeval z (A.coeff i j) =
      g (P.variation b₀ N m T δ j i).1.val := congrArg g (hA.2 i j)
  simp_rw [he]
  exact P.variation_independent b₀ N m T δ g hd hg

private theorem perturb_open [Fintype ι] (h : LinearAction T δ) (hm : N + 1 + 1 + n ≤ m)
    {g : MvPolynomial I k} {v : Fin (N+1) → I → K} {w u : I → K}
    (hx : P.OpenSections T δ m g v w u x) (y : J ⊕ J → k) :
    P.OpenSections T δ m g v w u (P.perturb x
      (Sum.elim (P.variation b₀ (N+1) m T δ) (P.variation b₀ (N+1+1) m T δ)) y) := by
  apply hx.perturb
  · rintro (j | j) <;> exact P.variation_compatible b₀ _ m T δ h j
  · rintro (j | j) i
    · exact P.boundedSections_le _ (P.variation_mem b₀ (N+1) m T δ (by omega) j i)
    · exact P.boundedSections_le _ (P.variation_mem b₀ (N+1+1) m T δ hm j i)
  · rintro (j | j) i
    · exact P.variation_jet b₀ (N+1) m T δ le_rfl (by omega) j i
    · exact P.variation_jet b₀ (N+1+1) m T δ (by omega) hm j i
end

/-- For fixed numerical bounds and root datum, the field-size threshold is
uniform in the pencil, the prescribed jets and the invariant coordinates. -/
theorem exists_simpleSections (D : RootDatum ρ U V) (n c m d N : ℕ) [NeZero n]
    (hc : 1 < c) (hm : c * (n-1) + (N+1) + 1 ≤ m) (hm' : N + 1 + 1 + n ≤ m) :
    ∃ q : ℕ, ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K],
      q < Nat.card k → Module.finrank k K = c → ∀ (P : DiagonalPencil k K n)
      (T : ToralGenerators k D) (δ : rootsOfUnity n K →* D.Aut), LinearAction T δ →
      (∀ i, m * T.degree i ≤ d) → ∀ (f : MvPolynomial I k), f.totalDegree ≤ d → Squarefree f →
      ∀ {l : ℕ} {g : MvPolynomial I k} {v : Fin (N+1) → I → K} {w u : I → K} {x : I → P.Pair},
        P.OpenSections T δ l g v w u x →
        ∃ z, P.OpenSections T δ m g v w u z ∧ SimpleSections.{u,b,0} P z f := by
  obtain ⟨q, hq⟩ := DiagonalChart.exists_simple.{u,u,0,u,b,0} (I × Fin c × Fin n) n c d
  refine ⟨q, ?_⟩
  intro k K _ _ _ _ _ hsize hd P T δ h hdeg f hf hs l g v w u x hx
  let _ := Fintype.ofFinite (rootsOfUnity n K)
  let b₀ := (Module.finBasis k K).reindex (finCongr hd)
  have hc' : 1 < Module.finrank k K := hd.symm ▸ hc
  obtain ⟨a, ha, hbound⟩ := hx.bounded h (m := m) (by rwa [hd])
  obtain ⟨A, hA, hb⟩ := P.models_of_bounded hbound
    (P.variation_mem b₀ (N+1) m T δ (by omega)) hdeg
  have he : Fintype.card Gal(K/k) = c := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
  have hne : ∀ i, (P.chart true).b i ≠ 0 := fun i => one_ne_zero
  obtain ⟨y, hy⟩ := hq hsize he _ hne A f hb hf hs
    (P.rank_of_models b₀ (N+1) m T δ hA hc')
  exact ⟨_, P.perturb_open b₀ N m T δ h hm' ha y, _,
    (hA.double (P.variation_fst_succ b₀ (N+1) m T δ)).specialize y, hy⟩

end Langlands.Endoscopy.Weighted.DiagonalPencil
