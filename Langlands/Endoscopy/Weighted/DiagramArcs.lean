import Langlands.Endoscopy.Weighted.DiagramCut
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullbackProof

/-! # Logarithmic lines for the quotient of a pair of fixed centers -/

noncomputable section
open Filter Topology Classical Module Langlands.CharZeroLocalField Langlands.LocalField
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily LogGerm Unramified InvariantCut InvariantCut.Characters

namespace LogGerm
variable {I J : Type} [Fintype I] [Fintype J] {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)}
  {R : J → I → ℤ} {p : ℕ} [Fact p.Prime]

/-- Map a line along an integral matrix with unit power factors on the target characters. -/
def LogLine.push (L : LogLine p S) (R : J → I → ℤ)
    (factors : ∀ α ∈ S', ∃ β ∈ S, ∃ m : ℕ, ¬ p ∣ m ∧ pullChar R α = m • β) :
    LogLine p S' where
  w j := ∑ i, R j i * L.w i
  d := L.d
  ne := L.ne
  factor := by
    intro α ha
    obtain ⟨β, hb, m, hm, hα⟩ := factors α ha
    obtain ⟨n, hn, hβ⟩ := L.factor β hb
    refine ⟨(m : ℤ) * n, ?_, ?_⟩
    · rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
      exact mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨hm, mt Int.natCast_dvd.mpr hn⟩)
    calc
      _ = ∑ i, pullChar R α i * L.w i := by
        simp only [pullChar, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = m * (∑ i, β i * L.w i) := by
        simp only [hα, Pi.smul_apply, nsmul_eq_mul, mul_assoc, Finset.mul_sum]
      _ = _ := by rw [hβ, mul_left_comm]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The two approximating polynomials agree on a tail up to errors tending to zero. -/
theorem PairedArcs.constant_eq (U : PairedArcs F S S' R)
    {f : Torus F J → ℂ} {g : Torus F I → ℂ} {a b : ℂ}
    (hf : Expansion S' coordinateRadius f a) (hg : Expansion S coordinateRadius g b)
    (he : GenericEq S (f ∘ torusMap R) g) : a = b := by
  obtain ⟨P, hp, hP⟩ := U.target.expansion hf
  obtain ⟨Q, hq, hQ⟩ := U.source.expansion hg
  have hu : U.source.Approximates (f ∘ torusMap R) P := by
    simpa only [ShiftArc.Approximates, Function.comp_apply, U.map] using hP
  have h := U.source.unique hu hQ (by
    filter_upwards [U.source.near.eventually he, U.source.regular] with k hk hr
    exact hk hr)
  rw [← hp, h, hq]

end LogGerm

namespace InvariantCut.Diagram
variable {D D' E A B : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
  {Γ Γ' : Type*} [Group Γ] [Group Γ'] {σ : Γ →* D.datum.Aut} {σ' : Γ' →* D'.datum.Aut}
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  (e : V ≃ₗ[ℝ] RealCocharacters D) (e' : V' ≃ₗ[ℝ] RealCocharacters D')
  {M : Set D.I} {M' : Set D'.I} (h : InvariantCut σ M) (h' : InvariantCut σ' M')
  {g : Γ} (hg : σ g = T.θ)
  (hk : ∀ x, image e' σ' M' x = 0 ↔ image e σ M (T.pull x) = 0)
variable {I J : Type} [Fintype I] [Fintype J] (b : Basis I ℤ (lattice e σ M))
  (c : Basis J ℤ (lattice e' σ' M'))
variable {T} {H G : BasedDatum.{0,0,0}} {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (period : ∀ i, Function.minimalPeriod T.θ.indexEquiv (P.ambient i) = P.d i)
variable (hr : IsRootSet (relativeRoots e σ Set.univ))
  (hr' : IsRootSet (relativeRoots e' σ' Set.univ))

include hg in
theorem pullReal_injective : Function.Injective (pullReal (matrix T e e' hk b c)) := by
  let R := matrix T e e' hk b c
  intro x y he
  funext j
  obtain ⟨v, hv, hz⟩ := matrix_lifts T e e' hg hk b c j
  have pair (z : J → ℝ) :
      ∑ i, pullReal R z i * (v i : ℝ) = ((∑ i, R j i * v i : ℤ) : ℝ) * z j := by
    calc
      _ = ∑ k, ((∑ i, R k i * v i : ℤ) : ℝ) * z k := by
        simp only [pullReal, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
      _ = _ := Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ h => by simp [R, hz k h]
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hv : ((∑ i, R j i * v i : ℤ) : ℝ) ≠ 0)
  rw [← pair, ← pair]
  exact congrArg (fun z : I → ℝ => ∑ i, z i * (v i : ℝ)) he

attribute [-instance] Fintype.decidablePiFintype

include hg C period in
theorem norm_mem (α : J → ℤ) (ha : α ∈ (h'.rootCoordinates e' c hr').characters) :
    ∃ i, rootLabel e b i ∈ (h.rootCoordinates e b hr).characters ∧
      (pullChar (matrix T e e' hk b c) α = restrictedNorm (σ g).indexEquiv (rootLabel e b) i ∨
       pullChar (matrix T e e' hk b c) α = 2 • restrictedNorm (σ g).indexEquiv (rootLabel e b) i) := by
  let := Fintype.ofFinite D.I
  obtain ⟨i, hi⟩ := matrix_norms e e' h' hg hk b c C period hr' α ha
  refine ⟨i, ?_, hi⟩
  rw [h.characters_eq e b hr, Finset.mem_erase]
  refine ⟨fun h0 => ?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [restrictedNorm_eq _ _ (rootLabel_action e b g), h0] at hi
  have hz : pullChar (matrix T e e' hk b c) α = 0 := by simpa using hi
  have he : pullReal (matrix T e e' hk b c) (fun j => (α j : ℝ)) =
      pullReal (matrix T e e' hk b c) 0 := by
    rw [map_zero]
    funext k
    change ∑ j, (matrix T e e' hk b c j k : ℝ) * (α j : ℝ) = 0
    have hu : ∑ j, matrix T e e' hk b c j k * α j = 0 := congrFun hz k
    exact_mod_cast hu
  apply (Finset.mem_erase.mp ha).1
  funext j
  exact Int.cast_injective (α := ℝ) (by
    simpa using congrFun (pullReal_injective e e' hg hk b c he) j)

private theorem period_bound {p : ℕ} (hc : Nat.card D.I + 1 < p) (θ : Equiv.Perm D.I) (i : D.I) :
    ¬ p ∣ Function.minimalPeriod θ i := by
  let := Fintype.ofFinite D.I
  have hp : 0 < Function.minimalPeriod θ i :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mpr (θ.injective.mem_periodicPts i)
  rw [Nat.card_eq_fintype_card] at hc
  exact Nat.not_dvd_of_pos_of_lt hp (lt_of_le_of_lt Function.minimalPeriod_le_card (by omega))

include hg C period in
theorem factors {p : ℕ} [Fact p.Prime] (hc : Nat.card D.I + 1 < p)
    (α : J → ℤ) (ha : α ∈ (h'.rootCoordinates e' c hr').characters) :
    ∃ β ∈ (h.rootCoordinates e b hr).characters, ∃ m : ℕ, ¬ p ∣ m ∧
      pullChar (matrix T e e' hk b c) α = m • β := by
  obtain ⟨i, hi, he⟩ := norm_mem e e' h h' hg hk b c C period hr hr' α ha
  have hn := period_bound (D := D) hc (σ g).indexEquiv i
  rw [restrictedNorm_eq _ _ (rootLabel_action e b g)] at he
  refine ⟨_, hi, ?_⟩
  rcases he with hu | hu
  · exact ⟨_, hn, hu⟩
  · have hpos : 0 < Nat.card D.I := Nat.card_pos_iff.mpr ⟨⟨i⟩, inferInstance⟩
    refine ⟨2 * Function.minimalPeriod (σ g).indexEquiv i, ?_, by rw [hu, mul_smul]⟩
    exact mt (Fact.out : p.Prime).dvd_mul.mp
      (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega), hn⟩)

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {rank dim : ℕ}
  (hb : ExponentialBound F rank dim) (hd : Nat.card D.I ≤ dim)

include hg C period hb hd in
omit [CharZero F] in
theorem twistRoots (hp : 5 < residueChar F) :
    TwistRoots F (h.rootCoordinates e b hr).characters (h'.rootCoordinates e' c hr').characters
      (matrix T e e' hk b c) := by
  have hc := (Nat.add_le_add_right hd 1).trans_lt hb.dim_add_one_lt
  exact ⟨hp, pullReal_injective e e' hg hk b c, D.I, inferInstance, (σ g).indexEquiv,
    rootLabel e b, rootLabel_action e b g, period_bound (D := D) hc _,
    norm_mem e e' h h' hg hk b c C period hr hr'⟩

include hg C period hb hd in
theorem pull_expansion (hp : 5 < residueChar F) {f : Torus F J → ℂ} {a : ℂ}
    (hf : Expansion (h'.rootCoordinates e' c hr').characters coordinateRadius f a) :
    Expansion (h.rootCoordinates e b hr).characters coordinateRadius
      (f ∘ torusMap (matrix T e e' hk b c)) a :=
  ((twistPullback F I J _ _ _ (twistRoots e e' h h' hg hk b c C period hr hr' hb hd hp)).2.2.2.2.2.2
    f a hf).1

/-- The pair uses a direction in the integral dual of the source root lattice. -/
def pairedArcs : PairedArcs F (h.rootCoordinates e b hr).characters
    (h'.rootCoordinates e' c hr').characters (matrix T e e' hk b c) := by
  let := Fintype.ofFinite D.I
  let _ : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  have hc := (Nat.add_le_add_right hd 1).trans_lt hb.dim_add_one_lt
  have hcard : (relativeRoots e σ Set.univ).card ≤ Nat.card D.I := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_image_le.trans (Finset.card_le_univ _)
  have line : Nonempty (LogLine (residueChar F) (h.rootCoordinates e b hr).characters) := by
    obtain ⟨w, d, hd', hfac⟩ := (h.rootCoordinates e b hr).exists_direction
      (p := residueChar F) (hcard.trans_lt (by omega))
    exact ⟨⟨w, d, hd', hfac⟩⟩
  let L := Classical.choice line
  let L' := L.push _ (factors e e' h h' hg hk b c C period hr hr' hc)
  exact ⟨L.scaledArc, L'.scaledArc, L.map_scaledArc _ L' rfl (fun _ => rfl)⟩

include hg C period hb hd in
/-- Compare constants along the quotient without pulling back the entire expansion. -/
theorem constant_eq {f : Torus F J → ℂ} {z : Torus F I → ℂ} {a d : ℂ}
    (hf : Expansion (h'.rootCoordinates e' c hr').characters coordinateRadius f a)
    (hz : Expansion (h.rootCoordinates e b hr).characters coordinateRadius z d)
    (he : GenericEq (h.rootCoordinates e b hr).characters (f ∘ torusMap (matrix T e e' hk b c)) z) :
    a = d :=
  (pairedArcs e e' h h' hg hk b c C period hr hr' hb hd).constant_eq hf hz he

end InvariantCut.Diagram
end Langlands.Endoscopy.Weighted
