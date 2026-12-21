import Langlands.Stabilization.Local.AuxiliaryDetection
import Langlands.Stabilization.Local.GeometricIndices
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper

/-! # Auxiliary inversion and small-support tests in a Levi chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local
open GroupScheme HarmonicAnalysis QuotientIntegration Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem transfer_coordinate {M : SourceSpace F} {Y : StableSpace F}
    (A : LocalMatching M Y) (T : M.tests.Q →ₗ[ℂ] Y.tests.Q) (ht : A.rows.IsTransfer T)
    (p : A.N.rows Y.E) (x : M.tests.Q) :
    Y.tests.eval p.val (T x) = A.N.twistRoot * auxiliaryValue A p x := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  refine (ht f p).trans ?_
  refine (A.A.row_apply M.d Y.s (fun r => NormData.consistent (A.reps r)) p f).trans ?_
  simp only [auxiliaryValue, auxiliarySum, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_assoc]
  rfl

theorem auxiliarySeparation : AuxiliarySeparation.{u,w} := by
  intro F _ _ _ _ _ Z laws transfer
  obtain ⟨T, ht, _, hi, _⟩ := transfer
  have separate (x y : Z.X.tests.Q) (h : ∀ e p,
      auxiliaryValue (Z.main e) p x = auxiliaryValue (Z.main e) p y) : x = y := by
    apply hi
    funext e
    apply (Z.main e).determines laws |>.eq_of_eval_eq
    intro p
    have eq := transfer_coordinate (Z.main e) ((LinearMap.proj e).comp T) (ht e) p
    exact (eq x).trans ((congrArg (_ * ·) (h e p)).trans (eq y).symm)
  intro x y
  refine ⟨⟨fun h e p => congrArg _ h, separate x y⟩, ?_⟩
  intro s hs
  constructor
  · intro hx e p hn
    have he := hs e p
    rw [hx, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hn
  · intro h
    apply separate
    intro e p
    rw [hs, map_zero]
    by_cases hn : s e p = 0
    · rw [hn, zero_mul]
    · rw [h e p hn, mul_zero]

private theorem normalized_of_avoids (G : SourceSpace F) (p : Regular G.α)
    (f : SchwartzBruhat (rationalPoints G.G))
    (avoid : ∀ g, f ((rationalTwist G.α).conj g p.val) = 0) :
    G.D.normalized G.d p f = 0 := by
  have hz : weightedOrbit (rationalTwist G.α) p.val (G.D.le p) G.D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, Pi.zero_apply, avoid g, mul_zero]
    · rfl
  change sqrtDiscriminant G.α p.val * orbital (rationalTwist G.α) p.val (G.D.le p)
    (G.D.neutral p) G.D.ω f = 0
  simp [orbital, hz]

variable [CharZero F]

/-- Isolate one orbit in a finite list. The others can meet each other and
can have arbitrary stabilizer character. -/
private theorem isolate (G : SourceSpace F) {I : Type u} [Finite I]
    (a : I → Regular G.α) (i : I)
    (ker : (rationalTwist G.α).centralizer (a i).val ≤ G.D.ω.ker)
    (sep : ∀ j, (rationalTwist G.α).IsConjugate ⊤ (a j).val (a i).val → j = i)
    (U : Set (rationalPoints G.G)) (hU : IsOpen U) (hi : (a i).val ∈ U) (b : ℂ) :
    ∃ f : SchwartzBruhat (rationalPoints G.G), Function.support f ⊆ U ∧
      G.D.normalized G.d (a i) f = b ∧ ∀ j, j ≠ i → G.D.normalized G.d (a j) f = 0 := by
  classical
  have proper (r : Regular G.α) := semisimpleOrbitProper G.G G.D.reductive G.α G.D.finiteOrder
    r.val (G.D.model r).toSemisimpleModel (G.D.le r)
  let others := ⋃ j : {j : I // j ≠ i},
    Set.range (cosetOrbit (rationalTwist G.α) (a j.val).val (G.D.le (a j.val)))
  have closed : IsClosed others := isClosed_iUnion_of_finite fun j => (proper _).isClosed_range
  have outside : (a i).val ∉ others := by
    intro h
    obtain ⟨j, q, hq⟩ := Set.mem_iUnion.mp h
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact j.property (sep j.val ⟨g, Subgroup.mem_top _, hq⟩)
  let S : Finset (Regular G.α) := {a i}
  have single (r : ↥S) : r.val = a i := Finset.mem_singleton.mp r.property
  obtain ⟨f, hf, he⟩ := orbitalInterpolation G.D G.d S
    (fun r t _ => Subtype.ext ((single r).trans (single t).symm)) (fun r => proper r.val)
    (fun r => by rw [single r]; exact ker) (fun r => G.D.discriminant_ne_zero r.val)
    (U ∩ othersᶜ) (hU.inter closed.isOpen_compl)
    (fun r => by rw [single r]; exact ⟨hi, outside⟩) (fun _ => b)
  refine ⟨f, hf.trans Set.inter_subset_left, he ⟨_, Finset.mem_singleton_self _⟩, ?_⟩
  intro j hj
  apply normalized_of_avoids
  intro g
  by_contra h
  exact (hf h).2 (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Quotient.mk _ g, rfl⟩)

theorem auxiliaryInterpolation : AuxiliaryInterpolation.{u} := by
  classical
  intro F _ _ _ _ _ G M Y L laws A p R a reg i ker sep U hU hi z
  let r := fun j : ↥R.reps => L.L.ambient ⟨j.val, reg j⟩
  let c := fun j : ↥R.reps => A.N.extend Y.E A.A.Δ p.val j.val.val * (M.D.index j.val : ℂ)⁻¹
  have hc : c i ≠ 0 := by
    have hn : 0 < M.D.index i.val := GeometricIndices.centralizerCount_pos (M.D.model i.val)
    have hΔ : A.N.extend Y.E A.A.Δ p.val i.val.val ≠ 0 := by
      rw [NormData.extend, dite_eq_left (R.classes.mem i)]
      exact Units.ne_zero _
    exact mul_ne_zero hΔ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨f, hf, he, hz⟩ := isolate G r i ker sep U hU hi (z / c i)
  refine ⟨f, hf, ?_⟩
  have ev (j : ↥R.reps) : M.tests.eval j.val (L.constant laws (G.tests.classOf f)) =
      G.D.normalized G.d (r j) f := L.eval laws ⟨j.val, reg j⟩ (G.tests.classOf f)
  simp only [auxiliaryValue, auxiliarySum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_coe_sort]
  change ∑ j : ↥R.reps, c j * M.tests.eval j.val (L.constant laws (G.tests.classOf f)) = z
  rw [Fintype.sum_eq_single i]
  · rw [ev, he, mul_div_cancel₀ _ hc]
  · intro j hji
    rw [ev, hz j hji, mul_zero]

theorem auxiliaryDetection : AuxiliaryDetectionStatement.{u,w} :=
  ⟨auxiliarySeparation, auxiliaryInterpolation⟩

end Langlands.Stabilization.Local
