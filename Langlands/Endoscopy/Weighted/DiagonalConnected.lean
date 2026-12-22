import Langlands.Endoscopy.Weighted.DiagonalTower
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Connectedness by specialization to a branch point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open Polynomial AdjoinRoot PrimeSpectrum

universe u v

private theorem preconnected_of_fibre {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] (f : X → Y) (ho : IsOpenMap f) (hc : IsClosedMap f) (y : Y)
    (h : ∀ x x', f x = y → f x' = y → x = x') : PreconnectedSpace X := by
  have hit (s : Set X) (hs : IsClopen s) (hne : s.Nonempty) : y ∈ f '' s := by
    have ht : IsClopen (f '' s) := ⟨hc _ hs.1, ho _ hs.2⟩
    rw [ht.eq_univ (hne.image f)]
    exact Set.mem_univ _
  refine preconnectedSpace_iff_clopen.mpr fun s hs => ?_
  by_cases he : s = ∅
  · exact Or.inl he
  right
  obtain ⟨x, hx, hf⟩ := hit s hs (Set.nonempty_iff_ne_empty.mpr he)
  by_contra hn
  obtain ⟨x', hx', hf'⟩ := hit sᶜ hs.compl (Set.nonempty_compl.mpr hn)
  exact hx' (h x x' hf hf' ▸ hx)

private theorem prime_mem {A : Type*} [CommRing A] (r : A) (n : ℕ)
    (p : PrimeSpectrum A) (hr : r ∈ p.asIdeal) (P : PrimeSpectrum (AdjoinRoot (X ^ n - C r)))
    (h : comap (algebraMap A _) P = p) (g : A[X]) :
    AdjoinRoot.mk _ g ∈ P.asIdeal ↔ g.coeff 0 ∈ p.asIdeal := by
  let f : A[X] := X ^ n - C r
  have hroot : root f ∈ P.asIdeal := by
    apply P.isPrime.mem_of_pow_mem n
    have e := eval₂_root f
    change eval₂ (of f) (root f) (X ^ n - C r) = 0 at e
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at e
    rw [e]
    rw [← h] at hr
    exact hr
  have hm : AdjoinRoot.mk f g - of f (g.coeff 0) ∈ P.asIdeal := by
    change AdjoinRoot.mk f g - AdjoinRoot.mk f (C (g.coeff 0)) ∈ _
    obtain ⟨q, hq⟩ := g.X_dvd_sub_C
    rw [← map_sub, hq, map_mul, mk_X]
    exact P.asIdeal.mul_mem_right _ hroot
  rw [← h]
  change AdjoinRoot.mk f g ∈ P.asIdeal ↔ of f (g.coeff 0) ∈ P.asIdeal
  exact ⟨fun hg => (P.asIdeal.sub_mem_iff_right hg).mp hm,
    fun hg => (P.asIdeal.sub_mem_iff_left hg).mp hm⟩

/-- Adjoining an `n`-th root of a function that vanishes somewhere preserves
preconnectedness. The map is open and closed and the fibre there has at most one point. -/
theorem preconnected_root {A : Type*} [CommRing A] [PreconnectedSpace (PrimeSpectrum A)]
    (r : A) (n : ℕ) (hn : 0 < n) (p : PrimeSpectrum A) (hr : r ∈ p.asIdeal) :
    PreconnectedSpace (PrimeSpectrum (AdjoinRoot (X ^ n - C r))) := by
  let f : A[X] := X ^ n - C r
  have hf : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have : Module.Free A (AdjoinRoot f) := hf.free_adjoinRoot
  have hh : (algebraMap A (AdjoinRoot f)).Finite := RingHom.finite_algebraMap.mpr hf.finite_adjoinRoot
  refine preconnected_of_fibre (comap (algebraMap A (AdjoinRoot f)))
    isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (isClosedMap_comap_of_isIntegral _ hh.to_isIntegral) p ?_
  intro P Q hP hQ
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  exact (prime_mem r n p hr P hP g).trans (prime_mem r n p hr Q hQ g).symm

variable {K : Type u} [Field K] {ι : Type v} (D : DiagonalChart K ι) (n : ℕ)

/-- The prime defined by a point of the chart over an extension field. -/
def pointPrime {L : Type*} [Field L] [Algebra K L] (x : L) (y : ι → L)
    (h : ∀ i, y i ^ n = D.rhs n x i) : PrimeSpectrum (D.Coord n) :=
  ⟨RingHom.ker (D.lift n x y h).toRingHom, RingHom.ker_isPrime _⟩

private theorem branch (hn : 0 < n) (i : ι) (hi : D.b i ≠ 0) :
    ∃ p : PrimeSpectrum ((D.erase i).Coord n), D.rhs n ((D.erase i).t n) i ∈ p.asIdeal := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-φ (D.a i) / φ (D.b i)) hn
  choose y hy using fun j => IsAlgClosed.exists_pow_nat_eq ((D.erase i).rhs n x j) hn
  refine ⟨(D.erase i).pointPrime n x y hy, ?_⟩
  change (D.erase i).lift n x y hy (D.rhs n ((D.erase i).t n) i) = 0
  have hb : φ (D.b i) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hi
  rw [rhs, map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, lift_t, hx,
    mul_div_cancel₀ _ hb, add_neg_cancel]

private theorem transfer {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    [PreconnectedSpace (PrimeSpectrum A)] : PreconnectedSpace (PrimeSpectrum B) := by
  let g := homeomorphOfRingEquiv e
  exact g.surjective.denseRange.preconnectedSpace g.continuous

/-- If each right-hand side has a branch point, the chart is preconnected. -/
theorem preconnected {ι : Type v} (D : DiagonalChart K ι) (n : ℕ) [Finite ι]
    (hn : 0 < n) (hb : ∀ i, D.b i ≠ 0) : PreconnectedSpace (PrimeSpectrum (D.Coord n)) := by
  by_cases h : Nonempty ι
  · obtain ⟨j⟩ := h
    have := (D.erase j).preconnected n hn (fun i => hb i.val)
    obtain ⟨p, hp⟩ := D.branch n hn j (hb j)
    have : PreconnectedSpace (PrimeSpectrum (AdjoinRoot (D.stepPoly n j))) :=
      preconnected_root _ n hn p hp
    exact transfer (D.stepEquiv n j).toRingEquiv
  · let _ : IsEmpty ι := not_nonempty_iff.mp h
    exact transfer (D.emptyEquiv n).toRingEquiv
termination_by Nat.card ι
decreasing_by exact Finite.card_subtype_lt (x := j) (fun hj => hj rfl)

theorem connected [Finite ι] (hn : 0 < n) (hb : ∀ i, D.b i ≠ 0) :
    ConnectedSpace (PrimeSpectrum (D.Coord n)) := by
  have : Nontrivial (D.Coord n) := ⟨⟨_, _, (D.injective_projection n hn).ne zero_ne_one⟩⟩
  exact { toPreconnectedSpace := D.preconnected n hn hb, toNonempty := inferInstance }

end Langlands.Endoscopy.Weighted.DiagonalChart
