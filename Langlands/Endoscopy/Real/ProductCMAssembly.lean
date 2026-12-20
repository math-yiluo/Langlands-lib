import Langlands.Endoscopy.Real.ProductCMPreparation
import Langlands.Endoscopy.Real.ProductRealScale
import Langlands.Endoscopy.Parameter.GlobalGLLocalization

/-! # Assembling an admissible product lift from cuspidal rows -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Global Parameter Parameter.GlobalGL
open NumberField (IsTotallyReal)

universe u v w
variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
  {s : Shape} {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
  {T : CentralTests s K} {n : ℕ} {H : Setting.{u,v} s K}

theorem Shape.smaller (s : Shape) (i : s.I) : (s.rank i : ℕ) < s.N := by
  obtain ⟨j, hj⟩ := s.hasS
  obtain ⟨k, hk⟩ := s.hasO
  have hS : 2 ≤ s.NS := by
    unfold NS
    simpa only [hj, ↓reduceIte] using Finset.single_le_sum
      (f := fun l : s.I => if s.kind l = .symplectic then 2 else (0 : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hO : (s.rank k : ℕ) ≤ s.NO := by
    unfold NO
    simpa only [hk, ↓reduceIte] using Finset.single_le_sum
      (f := fun l : s.I => if s.kind l = .symplectic then 0 else (s.rank l : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hi : (s.rank i : ℕ) ≤ 2 := by
    unfold rank
    cases s.kind i <;> simp [Kind.rank]
  have := (s.rank k).pos
  unfold N
  omega

/-- One distinguished specialization detects both the total degree and
any coincidences of global blocks. -/
theorem Lift.degree_elliptic (g : Lift H) (h : g.atReal u₀ = P.phi)
    (hd : ∀ i, H.C.dual _ (g.row i) = g.row i) :
    degree g.sum = s.N ∧ Elliptic H.C g.sum := by
  constructor
  · rw [← degree_localize (H.infinity u₀)]
    change degree (g.atReal u₀) = _
    rw [h, P.atDistinguished.degree_eq]
  · have he : (g.atReal u₀).Nodup := h.symm ▸ P.atDistinguished.distinct
    refine ⟨Multiset.Nodup.of_map _ he, ?_⟩
    intro b hb
    unfold Lift.sum assemble at hb
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
    exact congrArg (fun t => (⟨s.rank i, t, 1⟩ : Block H.C.Class)) (hd i)

namespace CM

variable {F : Family K (Negative s)} {A : Preparation F P u₀ T n}

/-- Cuspidal labels realizing the complete local lists, with individual
self-duality and membership in the indicated simple images. -/
structure Realization (A : Preparation F P u₀ T n) (H : Setting.{u,v} s K) where
  satake : FinitePlace K → Symplectic s → ℂˣ
  row : Rows s H.C.Class
  real : ∀ v i, H.infinity v _ (row i) = A.real v i
  finite : ∀ v i, H.finite v _ (row i) = A.finite v (H.recMap v) (satake v) i
  automorphic : ∀ i, H.realizes _ (row i) (fun v => A.real v i)
    (fun v => A.finite v (H.recMap v) (satake v) i)
  simple : ∀ i, H.simpleImage i (F.rowDet i) (row i)
  dual : ∀ i, H.C.dual _ (row i) = row i

namespace Realization

variable (R : Realization A H) (δ : Kˣ) (chart : ∀ v, RealIdentification s δ v)

/-- The exceptional set is exactly the union of the CM ramification sets. -/
def lift : Lift H where
  delta := δ
  det := F.rowDet
  row := R.row
  exceptional := F.exceptional
  chart := chart

theorem weights (v : InfinitePlace K) :
    AtWeights (R.lift δ chart) v (if v = u₀ then P.initial else P.scaled n) := by
  intro i
  apply (model_iff _ _ _).mpr
  exact (R.real v i).trans (congrFun (A.real_eq v) i)

theorem atFinite (v : FinitePlace K) : (R.lift δ chart).atFinite v =
    assemble (A.finite v (H.recMap v) (R.satake v)) := by
  unfold Lift.atFinite Lift.sum localize assemble
  rw [Multiset.map_map]
  exact congrArg (fun f => Finset.univ.val.map f) (funext fun i =>
    congrArg (fun t => (⟨s.rank i, t, 1⟩ : Block (LocalLabel .nonarchimedean (WeilAt v))))
      (R.finite v i))

/-- Image and central test conditions involving the collection of labels. -/
structure Compatible : Prop where
  tests : H.realizesTests u₀ T R.row
  product : H.productImage δ F.productDet (assemble R.row)
  finite : ∀ v, H.finiteImage v δ (F.productDet.comp (finiteClassInclusion K v))
    (assemble (A.finite v (H.recMap v) (R.satake v)))

theorem prescribed (ha : Admissible P u₀ T n) (hc : R.Compatible δ) :
    Prescribed P u₀ T n (R.lift δ chart) := by
  have hw := R.weights δ chart u₀
  rw [ite_eq_left rfl] at hw
  have he := AtWeights.distinguished (P := P) hw
  obtain ⟨hd, hell⟩ := (R.lift δ chart).degree_elliptic (P := P) he R.dual
  refine ⟨s.smaller, ?_, R.simple, F.rowDet_sq, fun _ => F.rowDet_of_symplectic,
    hc.product, F.productDet_binary P.atDistinguished.series, hd, generic_assemble _, hell,
    hc.tests, ?_, ?_, fun v i => F.rowDet_real i v, he, hw, ?_⟩
  · intro i
    change H.realizes _ (R.row i) (fun v => H.infinity v _ (R.row i))
      (fun v => H.finite v _ (R.row i))
    simp_rw [R.real, R.finite]
    exact R.automorphic i
  · intro v
    rw [R.atFinite]
    exact hc.finite v
  · intro v
    exact F.finiteCondition (A.pair v) (R.satake v) (R.lift δ chart) rfl
      (Finset.Subset.refl _) (fun i => (R.finite v i).symm)
  · intro v
    have hv := R.weights δ chart v.1
    rw [ite_eq_right v.2] at hv
    obtain ⟨x, hx, hz⟩ := ha.2.2.2
    have heq := hv.eq_of_discrete hx
    exact ⟨heq.symm ▸ hx, hv, heq.symm ▸ hz⟩

end Realization

/-- A fixed family and marked datum work at all large admissible scales
if the cuspidal rows and image conditions can be supplied there. -/
theorem Family.single (F : Family K (Negative s)) (δ : Kˣ)
    (chart : ∀ v, RealIdentification s δ v) (hs : ∀ i : Orthogonal s, T.Signs i.2)
    (h : 1 < Module.finrank ℚ K → ∃ B : ℕ, ∀ n ≥ B, Admissible P u₀ T n →
      ∀ A : Preparation F P u₀ T n, ∃ R : Realization A H, R.Compatible δ) :
    SingleFieldStatement P u₀ H T := by
  intro hK
  obtain ⟨B, hB⟩ := h hK
  refine ⟨B, fun n hn ha => ?_⟩
  obtain ⟨a⟩ := F.prepare ha.2.2.1 hs
  obtain ⟨r, hr⟩ := hB n hn ha a
  exact ⟨_, r.prescribed δ chart ha hr⟩

end CM
end Langlands.Endoscopy.Real.ProductGlobalization
