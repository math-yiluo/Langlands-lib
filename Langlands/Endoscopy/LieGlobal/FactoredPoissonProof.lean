import Langlands.Endoscopy.LieGlobal.FactoredPoisson
import Langlands.Endoscopy.LieGlobal.StablePoissonProof
import Langlands.Endoscopy.LieGlobal.StableCovolumeProof

/-! # Extracting the common covolume from the stable expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Weighted.RationalLie

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {f : Additive (lieKernel G (Adeles k)) → ℂ}

local notation "V" => Additive (lieKernel G k)
local notation "L" => AlgebraicClosure k

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

/-- Contribution is constant on rational conjugacy classes. -/
theorem contributing_of_adjoint {X Y : V} (a : RationalGroupPoints k G)
    (ha : adjoint G k a X = Y) (hy : Y ∈ contributing f) : X ∈ contributing f := by
  obtain ⟨g, hg⟩ := hy
  refine ⟨rationalNormOne k G a⁻¹ * g, ?_⟩
  rw [Subgroup.coe_mul, rationalNormOne_val, mul_inv_rev, ← map_inv, inv_inv]
  rw [← ha] at hg
  unfold conjugateValue at hg ⊢
  rw [adjoint_naturality] at hg
  rw [map_mul (adjoint G (Adeles k))]
  exact hg

variable [LocallyOfFiniteType G.X.hom]

theorem LieOrbitalMeasures.integral_zero_of_not_contributing {X : V}
    (M : LieOrbitalMeasures X) (hX : X ∉ contributing f) : M.integral f = 0 := by
  have hz (g : normOneSubgroup k G) : conjugateValue g.val⁻¹ f X = 0 :=
    Classical.byContradiction fun h => hX ⟨g, h⟩
  simp only [LieOrbitalMeasures.integral, hz, integral_zero]

variable {I : Type u} {P : Set (Additive (lieKernel G k))}
  {r : I → Additive (lieKernel G k)} {s : ℂ}

private theorem extract_mass {D : I → Type u} (a : I → ℂ) (b t : ∀ i, D i → ℂ)
    (he : ∀ i d, t i d = a i * b i d)
    (hz : ∀ i, a i = 0 → ∀ d, b i d = 0)
    (hi : ∀ i, Summable (t i)) (ho : HasSum (fun i => ∑' d, t i d) s) :
    (∀ i, Summable (b i)) ∧ HasSum (fun i => a i * ∑' d, b i d) s := by
  constructor
  · intro i
    by_cases h : a i = 0
    · rw [show b i = fun _ => 0 from funext (hz i h)]
      exact summable_zero
    · exact (summable_mul_left_iff h).mp ((hi i).congr (he i))
  · refine ho.congr_fun fun i => ?_
    symm
    exact (tsum_congr (he i)).trans tsum_mul_left

private theorem positive_of_meeting (i : I) (M : LieOrbitalMeasures (r i))
    (N : ∀ d : LieClasses L (r i), LieOrbitalMeasures (classVector L (r i) d))
    (hN : ∀ d, (N d).rational Set.univ = M.rational Set.univ)
    (hp : ∀ d, classVector L (r i) d ∈ contributing f → 0 < ((N d).rational Set.univ).toReal)
    (X : V) (hX : X ∈ contributing f) (hx : X ∈ LieKernel.stable G L (r i)) :
    0 < (M.rational Set.univ).toReal := by
  obtain ⟨d, a, ha⟩ := classVector_covers L (X := r i) (Y := X) hx
  have h := hp d (contributing_of_adjoint (f := f) a ha hX)
  exact (congrArg (fun v : ENNReal => 0 < v.toReal) (hN d)).mp h

private theorem factor_terms (M : ∀ i, LieOrbitalMeasures (r i)) (N : ClassMeasures r)
    (hN : ∀ i d, (N i d).rational Set.univ = (M i).rational Set.univ)
    (hi : ∀ i d, (N i d).Converges f ∧ (classVector L (r i) d ∈ contributing f →
      0 < ((N i d).rational Set.univ).toReal))
    (hinner : ∀ i, Summable (fun d => (N i d).term f))
    (houter : HasSum (fun i => ∑' d, (N i d).term f) s) : HasFactoredSum r M N f s := by
  let w (i : I) := (((M i).rational Set.univ).toReal : ℂ)
  have hterm (i : I) (d : LieClasses L (r i)) :
      (N i d).term f = w i * (N i d).integral f :=
    congrArg (fun v : ENNReal => (v.toReal : ℂ) * (N i d).integral f) (hN i d)
  refine ⟨fun i d => (hi i d).1,
    extract_mass (D := fun i => LieClasses L (r i)) w (fun i d => (N i d).integral f)
      (fun i d => (N i d).term f) hterm ?_ hinner houter⟩
  intro i hv d
  refine LieOrbitalMeasures.integral_zero_of_not_contributing (f := f) (N i d) ?_
  intro hd
  have hp := (hi i d).2 hd
  have hp' := (congrArg (fun v : ENNReal => 0 < v.toReal) (hN i d)).mp hp
  exact (Complex.ofReal_ne_zero.mpr hp'.ne') hv

set_option maxHeartbeats 500000 in
/-- Factoring one side, including the classes where the real conversion
of the covolume vanishes. -/
theorem HasStableExpansion.factor (hs : HasStableExpansion f s)
    (hP : contributing f ⊆ P) (hreg : ∀ X ∈ P, RegularTorus X) (hr : StableBases L P r)
    (M : ∀ i, LieOrbitalMeasures (r i)) (N : ClassMeasures r)
    (hN : ∀ i d, (N i d).rational Set.univ = (M i).rational Set.univ) :
    (∀ i, ∀ X ∈ contributing f, X ∈ LieKernel.stable G L (r i) →
      0 < ((M i).rational Set.univ).toReal) ∧ HasFactoredSum r M N f s := by
  have h := (hs.2.2 P hP hreg r hr).2 (fun d => N d.1 d.2)
  exact ⟨fun i => positive_of_meeting (f := f) (r := r) i (M i) (N i) (hN i)
      (fun d => (h.1 ⟨i,d⟩).2),
    factor_terms (f := f) (s := s) (r := r) M N hN (fun i d => h.1 ⟨i,d⟩) h.2.1 h.2.2⟩

set_option maxHeartbeats 1400000 in
theorem factoredPoisson : FactoredPoissonStatement.{u} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he' F s U K
  let : Countable (Additive (lieKernel G k)) := (lieRow c (.of k k)).injective.countable
  obtain ⟨hs, hs'⟩ := stablePoisson hG c B hB ψ hψ f hf he he'
  refine ⟨fun X hX => Or.elim hX (hs.1 X) (hs'.1 X), exists_stableBases K U, ?_⟩
  intro P hP hreg I r hr
  have hbase (i : I) := hreg _ (hr.1 i)
  refine ⟨fun i => (lieOrbital hG c (r i)).2.2.1 (toral_of_regular (hbase i)).commute, ?_⟩
  intro M
  have transported (i : I) (d : LieClasses K (r i)) :
      ∃ N : LieOrbitalMeasures (classVector K (r i) d),
        N.rational Set.univ = (M i).rational Set.univ ∧
        ∃ E : adelicLieStabilizer (r i) ≃ₜ* adelicLieStabilizer (classVector K (r i) d),
          N.stabilizer = (M i).stabilizer.map E ∧
          ∀ x : adelicLieStabilizer (r i), x.val ∈ principalLieStabilizer (r i) ↔
            (E x).val ∈ principalLieStabilizer (classVector K (r i) d) := by
    have hd := classVector_stable K (r i) d
    obtain ⟨E, hE, ht⟩ := stableCovolume K hG c (hbase i)
      (regular_of_stable hG (hbase i) hd) hd
    obtain ⟨N, hμ, hv⟩ := ht (M i)
    exact ⟨N, hv, E, hμ, hE⟩
  choose N hN using transported
  have hP₁ : contributing f ⊆ P := Set.Subset.trans Set.subset_union_left hP
  have hP₂ : contributing F ⊆ P := Set.Subset.trans Set.subset_union_right hP
  refine ⟨⟨N, hN⟩, ?_, fun A hA =>
    ⟨(HasStableExpansion.factor hs hP₁ hreg hr M A hA).2,
      (HasStableExpansion.factor hs' hP₂ hreg hr M A hA).2⟩⟩
  rintro i ⟨X, hX | hX, hx⟩
  · exact (HasStableExpansion.factor hs hP₁ hreg hr M N (fun i d => (hN i d).1)).1 i X hX hx
  · exact (HasStableExpansion.factor hs' hP₂ hreg hr M N (fun i d => (hN i d).1)).1 i X hX hx

end Langlands.Endoscopy.LieGlobal
