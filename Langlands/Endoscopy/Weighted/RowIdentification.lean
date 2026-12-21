import Langlands.Endoscopy.Weighted.DescentRows
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof

/-! # Identifying Lie rows in two presentations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieDescentRow

open ActionOrbital MulAction MeasureTheory QuotientIntegration
open scoped Classical

universe t a b i j k a' b' i' j' k'
variable {F : Type t} [Field F]
  {A : LieDescentRow.{t,a,b,i,j,k} F} {B : LieDescentRow.{t,a',b',i',j',k'} F}

/-- Compare the class integrals of two realizations using the group, Lie
algebra and real height space maps. A rational conjugation may depend on
the class. The two lists of parabolics need only give the same vertices. -/
structure Coordinates (A : LieDescentRow.{t,a,b,i,j,k} F)
    (B : LieDescentRow.{t,a',b',i',j',k'} F) (c : A.D.C) (d : B.D.C) where
  group : A.D.G ≃* B.D.G
  lie : A.D.L ≃ₗ⁅F⁆ B.D.L
  action : ∀ g : A.D.G, ∀ v : A.D.L, lie (g • v) = group g • lie v
  lattice : ∀ v, lie v ∈ B.D.U ↔ v ∈ A.D.U
  r : B.D.G
  rational : ∃ f : B.D.L ≃ₗ⁅F⁆ B.D.L, ∀ v, f v = r • v
  point : r • lie (A.D.point c) = B.D.point d
  E : LeftQuotient (stabilizer A.D.G (A.D.point c)) ≃ᵐ
    LeftQuotient (stabilizer B.D.G (B.D.point d))
  quotient : ∀ g : A.D.G, E (Quotient.mk _ g) = Quotient.mk _ (r * group g)
  measure : MeasurePreserving E (A.m.ν c) (B.m.ν d)
  realMap : A.D.V ≃ₗ[ℝ] B.D.V
  volume : B.D.μ = A.D.μ.map realMap
  vertices : ∀ q, ∃ u, Set.range (B.D.Y d (E q)) =
    Set.range (fun i => u + realMap (A.D.Y c q i))

namespace Coordinates
variable {c : A.D.C} {d : B.D.C} (T : Coordinates A B c d)

theorem test (q : LeftQuotient (stabilizer A.D.G (A.D.point c))) :
    orbitFunction B.D.G (B.D.point d) (unitTest B.D.U) (T.E q) =
    orbitFunction A.D.G (A.D.point c) (unitTest A.D.U) q := by
  induction q using Quotient.inductionOn with
  | _ g =>
    rw [T.quotient]
    change unitTest B.D.U ((T.r * T.group g)⁻¹ • B.D.point d) =
      unitTest A.D.U (g⁻¹ • A.D.point c)
    rw [← T.point, mul_inv_rev, mul_smul, inv_smul_smul, ← map_inv, ← T.action]
    simp only [unitTest, Set.indicator, T.lattice]

theorem weight (q : LeftQuotient (stabilizer A.D.G (A.D.point c))) :
    arthurWeight B.D.μ (B.D.Y d (T.E q)) = arthurWeight A.D.μ (A.D.Y c q) := by
  obtain ⟨u, hu⟩ := T.vertices q
  have h := weightTransport A.D.μ B.D.μ T.realMap 1 one_pos
    (by rw [one_smul, T.volume]) 1 one_pos u (A.D.Y c q)
  simp only [arthurWeight, hu, one_smul, NNReal.coe_one, one_pow, one_mul] at h ⊢
  exact h

include T in
theorem integral [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    B.D.term B.m d = A.D.term A.m c := by
  obtain ⟨f, hf⟩ := T.rational
  have hd : lieDiscriminant F (B.D.point d) = lieDiscriminant F (A.D.point c) := by
    rw [← T.point, ← hf, lieDiscriminant_equiv, LeviDiscriminant.lieDiscriminant_lieEquiv]
  unfold LieSumData.term weightedLieIntegral lieDiscriminantFactor arthurIntegral
  rw [hd, ← T.measure.integral_comp']
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by
    simp only [arthurIntegrand, T.test, T.weight])

end Coordinates

/-- Use the same scalar and match the two finite sets of rational classes.
Only nonzero faces need a comparison of factors and quotient integrals. -/
structure Identification (A : LieDescentRow.{t,a,b,i,j,k} F)
    (B : LieDescentRow.{t,a',b',i',j',k'} F) where
  scalar : B.scalar = A.scalar
  classes : A.D.C ≃ B.D.C
  factor : A.scalar ≠ 0 → ∀ c, B.factor (classes c) = A.factor c
  coord : A.scalar ≠ 0 → ∀ c, Coordinates A B c (classes c)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem Identification.term_eq (T : Identification A B) (c : A.D.C) :
    B.term (T.classes c) = A.term c := by
  rw [term, term, T.scalar]
  by_cases h : A.scalar = 0
  · rw [h, zero_mul, zero_mul]
  rw [T.factor h, (T.coord h c).integral]

variable {Λ Λ' R : Type*} [Fintype Λ] [Fintype Λ']
  {W : Λ → LieDescentRow.{t,a,b,i,j,k} F} {W' : Λ' → LieDescentRow.{t,a',b',i',j',k'} F}
  {J : R → ℂ}

/-- Identify rows without losing the original group-class fibres or the
degree of the average over twists. -/
theorem Groups.reindex (h : Groups W J) (e : Λ' ≃ Λ)
    (T : ∀ L, Identification (W (e L)) (W' L)) : Groups W' J := by
  let : ∀ L, Fintype (W L).D.C := fun _ => Fintype.ofFinite _
  let : ∀ L, Fintype (W' L).D.C := fun _ => Fintype.ofFinite _
  obtain ⟨n, hn, f, hf⟩ := h
  refine ⟨n, hn, fun L s c => f (e L) s ((T L).classes.symm c), fun r => ?_⟩
  rw [hf]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro L
  apply Finset.sum_congr rfl
  intro s _
  symm
  apply Fintype.sum_equiv (T L).classes
  intro c
  simp only [Equiv.symm_apply_apply, (T L).term_eq]

end Langlands.Endoscopy.Weighted.LieDescentRow
