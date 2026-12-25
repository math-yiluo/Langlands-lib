import Langlands.Stabilization.Local.Schwartz.Coefficient
import Langlands.Stabilization.Local.HeightCutoffProof

/-! # Height coefficients of compactly supported tests and of their orbital classes

The theorem `coefficient` proves `CoefficientStatement`: the relations (1)–(4) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.7, for compactly supported tests and for their orbital classes. -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Schwartz

open Spectral HarmonicAnalysis BaseChange

universe u v w t

/-- A finitely supported family on the lattice decreases rapidly. -/
theorem rapidlyDecreasing_of_finite {V : Type u} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V} (c : Λ → ℂ) (hc : (Function.support c).Finite) :
    RapidlyDecreasing c := by
  intro l N
  refine ⟨∑ x ∈ hc.toFinset, |l x| ^ N * ‖c x‖, fun x => ?_⟩
  by_cases hx : c x = 0
  · rw [hx, norm_zero, mul_zero]
    exact Finset.sum_nonneg fun y _ => by positivity
  · exact Finset.single_le_sum (f := fun y : Λ => |l y| ^ N * ‖c y‖)
      (fun y _ => by positivity) (hc.mem_toFinset.mpr hx)

section Compact

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

omit [Module ℝ V] in
/-- The slice of a compact test at height `X` is its product with the indicator of that
height, written with `heightMultiply`. -/
theorem slice_includeTest (D : HeightChart G Λ) (φ : SchwartzBruhat G) (X : Λ) :
    D.slice X (D.includeTest φ) =
      heightMultiply D.linear D.loc D.origin (fun z => if z = X then 1 else 0) φ := by
  apply Subtype.ext
  funext g
  change HeightChart.point X (D.height g) * φ g =
    (if D.origin + D.linear (Additive.ofMul g) = X then 1 else 0) * φ g
  by_cases h : D.origin + D.linear (Additive.ofMul g) = X <;>
    simp [HeightChart.point, HeightChart.height, h]

omit [Module ℝ V] in
/-- A compact test has only finitely many nonzero slices, and its product with any
function of the height is the corresponding combination of these slices. -/
theorem exists_slice_expansion (D : HeightChart G Λ) (φ : SchwartzBruhat G) :
    ∃ S : Finset Λ, (∀ X ∉ S, D.slice X (D.includeTest φ) = 0) ∧
      ∀ b : Λ → ℂ, heightMultiply D.linear D.loc D.origin b φ =
        ∑ x ∈ S, b x • D.slice x (D.includeTest φ) := by
  obtain ⟨S, -, he⟩ := heightMultiply_expansion D.linear D.loc D.origin φ 0
  refine ⟨S, fun X hX => ?_, fun b => ?_⟩
  · rw [slice_includeTest, he]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxX : x ≠ X := fun h => hX (h ▸ hx)
    simp [hxX]
  · rw [he b]
    simp only [slice_includeTest]

omit [Module ℝ V] in
/-- Any distribution, evaluated on the product of a compact test with a function of the
height, is the finite sum of the height coefficients weighted by that function. -/
theorem exists_heightCoefficient_expansion (D : HeightChart G Λ) (T : Distribution G)
    (φ : SchwartzBruhat G) :
    ∃ S : Finset Λ, (∀ X ∉ S, D.slice X (D.includeTest φ) = 0) ∧
      ∀ b : Λ → ℂ, T (heightMultiply D.linear D.loc D.origin b φ) =
        ∑ x ∈ S, b x * heightCoefficient D T (D.includeTest φ) x := by
  obtain ⟨S, hS, he⟩ := exists_slice_expansion D φ
  refine ⟨S, hS, fun b => ?_⟩
  rw [he b, map_sum]
  simp only [map_smul, smul_eq_mul, heightCoefficient]

variable [MeasurableSpace G] [BorelSpace G] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The twisted trace at the complex twist `l` is the original twisted trace of the test
multiplied by `exp ∘ l` of the height. -/
theorem complexTrace_eq_heightMultiply (D : HeightChart G Λ) (dg : Measure G)
    [dg.IsHaarMeasure] (ρ : Representation ℂ G W) (hρ : IsAdmissible ρ)
    (A : Module.End ℂ W) (l : V →ₗ[ℝ] ℂ) (φ : SchwartzBruhat G) :
    complexTrace D dg ρ hρ A l φ = twistedDistribution dg ρ hρ A
      (heightMultiply D.linear D.loc D.origin (fun x => Complex.exp (l (x : V))) φ) := by
  have hop : IsOpen ((complexCharacter D l).ker : Set G) :=
    D.loc {x | Units.mk0 (Complex.exp (l x)) (Complex.exp_ne_zero _) = 1}
  rw [complexTrace, twistedDistribution_smul,
    twistedDistribution_twist_eq_comp dg ρ hρ A _ hop, LinearMap.smul_apply,
    LinearMap.comp_apply, ← map_smul]
  apply congrArg (twistedDistribution dg ρ hρ A)
  apply Subtype.ext
  funext g
  change Complex.exp (l (D.origin : V)) *
      (Complex.exp (l (D.linear (Additive.ofMul g) : V)) * φ g) =
    Complex.exp (l ((D.origin + D.linear (Additive.ofMul g) : Λ) : V)) * φ g
  simp only [AddSubgroup.coe_add, map_add, Complex.exp_add, mul_assoc]

/-- For a compact test: finitely many nonzero slices, the finite exponential sum (2) of
VIII.1.7 for the complex twists, the series (4) for the imaginary twists, and the
rapid decay (3) of the height coefficients. -/
theorem compactCoefficient : CompactCoefficientStatement.{u, v, w} := by
  intro V _ _ Λ G _ _ _ _ _ _ _ _ D dg _ W _ _ ρ hρ A φ
  dsimp only
  obtain ⟨S, hS, hsum⟩ :=
    exists_heightCoefficient_expansion D (twistedDistribution dg ρ hρ A) φ
  have hc : ∀ X ∉ S, heightCoefficient D (twistedDistribution dg ρ hρ A)
      (D.includeTest φ) X = 0 := fun X hX => by
    simp only [heightCoefficient, hS X hX, map_zero]
  refine ⟨?_, fun l => ?_, fun μ => ?_, fun 𝒯 T _ => ?_⟩
  · exact S.finite_toSet.subset fun X hX => by_contra fun h => hX (hS X h)
  · rw [complexTrace_eq_heightMultiply, hsum,
      finsum_eq_sum_of_support_subset _ (s := S) fun X hX => by_contra fun h =>
        hX (by simp only [hc X h, mul_zero])]
  · rw [imaginaryTrace_eq_heightMultiply, hsum, spectralFunction, series,
      tsum_eq_sum fun X hX => by rw [hc X hX, mul_zero]]
  · refine rapidlyDecreasing_of_finite _ (S.finite_toSet.subset fun X hX =>
      by_contra fun h => hX ?_)
    simp only [heightCoefficient, hS X h, map_zero]

end Compact

section Class

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G Λ} {ι : Type t}

omit [Module ℝ V] in
/-- The height component of the class of an almost compact test is the class of its
slice. -/
theorem component_mkQ (O : OrbitalChart D ι) (X : Λ) (φ : D.ac) :
    O.component X (O.almost.kernel.mkQ φ) = O.compact.kernel.mkQ (D.slice X φ) :=
  Submodule.mapQ_apply _ _ _ _

omit [Module ℝ V] in
/-- The inclusion of compact classes sends the class of a compact test to the class of
the test. -/
theorem ofCompact_mkQ (O : OrbitalChart D ι) (f : SchwartzBruhat G) :
    O.ofCompact (O.compact.kernel.mkQ f) = O.almost.kernel.mkQ (D.includeTest f) :=
  Submodule.mapQ_apply _ _ _ _

/-- Height coefficients of classes are those of tests for the pulled-back form, and a
compact class has finitely many nonzero components and is Schwartz. -/
theorem orbitalClassCoefficient : ClassCoefficientStatement.{u, v, t} := by
  intro V _ _ Λ G _ _ _ _ _ _ D ι O
  have hfin : ∀ c : O.compact.Q, {X : Λ | O.component X (O.ofCompact c) ≠ 0}.Finite := by
    intro c
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨S, hS, -⟩ := exists_slice_expansion D f
    refine S.finite_toSet.subset fun X hX => by_contra fun h => hX ?_
    rw [ofCompact_mkQ, component_mkQ, hS X h, map_zero]
  refine ⟨fun T φ => ?_, fun c => ⟨hfin c, fun 𝒯 T _ => ?_⟩⟩
  · funext X
    rw [classCoefficient, component_mkQ]
    rfl
  · refine rapidlyDecreasing_of_finite _ ((hfin c).subset fun X hX h => hX ?_)
    rw [classCoefficient, h, map_zero]

end Class

/-- The compact-test and orbital-class relations of VIII.1.7 (1)–(4). -/
theorem coefficient : CoefficientStatement.{u, v, w, t} :=
  ⟨compactCoefficient, orbitalClassCoefficient⟩

end Langlands.Stabilization.Local.Schwartz
