import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetGradingStatement
import Langlands.Representation.RealReductive.SubgroupCharacterDifferentialProof
import Langlands.Representation.RealReductive.PrincipalBracketPairingProof
import Langlands.Representation.RealReductive.GradedBracketPartnersProof
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # From genericity to the Jacquet grading -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (B : ParabolicPair R)

private theorem positive_span (D : B.splitPart) (hd : ∀ i : B.simpleRestrictedRoots, i.val D = 1)
    (V : Submodule ℝ R.lieAlgebra)
    (hv : ∀ k : ℤ, 0 < k → ∀ X : R.lieAlgebra,
      ⁅(⟨D, B.splitPart_le D.property⟩ : R.lieAlgebra), X⁆ = (k : ℝ) • X → X ∈ V)
    {Z : R.lieAlgebra} (hz : (Z : 𝔸) ∈ B.nilradical) : Z ∈ V := by
  have hD : D ∈ B.openPositiveChamber :=
    B.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr fun i => by rw [hd]; norm_num
  have hsub : B.nilradical ≤ V.map R.lieAlgebra.toSubmodule.subtype := by
    refine iSup₂_le fun α ha X hx => ?_
    obtain ⟨n, hn⟩ := B.exists_sum_simpleRestrictedRoots ha
    let k : ℤ := ↑(∑ i, n i)
    have he : α D = (k : ℝ) := by
      rw [hn]
      simp only [LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply,
        hd, smul_eq_mul, mul_one, k, Int.cast_natCast, Nat.cast_sum, Int.cast_sum]
    have hk := hD α ha
    rw [he] at hk
    obtain ⟨hl, hX⟩ := B.mem_rootSpace.mp hx
    refine ⟨⟨X, hl⟩, hv k (by exact_mod_cast hk) _ (Subtype.ext ?_), rfl⟩
    rw [← he]
    exact hX D
  obtain ⟨X, hx, he⟩ := hsub hz
  exact (show X = Z from Subtype.ext he) ▸ hx

private theorem ordered_jacquet_grading {U : Subgroup G} (χ : U →* ℂˣ)
    (f : R.lieAlgebra →ₗ[ℝ] ℝ) (D : R.lieAlgebra)
    (hflow : ∀ k : ℤ, 0 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X →
      ∀ t : ℝ, R.exp (t • X) ∈ U)
    (hder : ∀ (X : R.lieAlgebra) (a : ℝ → U), (∀ t, (a t : G) = R.exp (t • X)) →
      HasDerivAt (fun t => (χ (a t) : ℂ)) (f X * Complex.I) 0)
    (hhi : ∀ k : ℤ, 1 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X → f X = 0)
    (hpair : ∀ k : ℤ, 0 < k → ∀ X : R.lieAlgebra, ⁅D, X⁆ = (k : ℝ) • X → X ≠ 0 →
      ∃ Y : R.lieAlgebra, ⁅D, Y⁆ = ((1 - k : ℤ) : ℝ) • Y ∧ f ⁅X, Y⁆ ≠ 0) :
    ∃ d : JacquetGrading R χ, d.D = D ∧ ∀ X : R.lieAlgebra, d.ψ X = f X * Complex.I := by
  obtain ⟨n, w, X, Y, ho, hp, hx, hy, hs, he⟩ := gradedBracketPartners D f hpair
  let ψ : R.lieAlgebra →ₗ[ℝ] ℂ := f.smulRight Complex.I
  have hψ (Z : R.lieAlgebra) : ψ Z = f Z * Complex.I := by
    change f Z • Complex.I = _
    rw [Complex.real_smul]
  let a (i : Fin n) (t : ℝ) : U := ⟨_, hflow (w i) (hp i) (X i) (hx i) t⟩
  refine ⟨⟨n, D, w, X, Y, ψ, a, ho, hp, hx, hy, hs, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩,
    rfl, hψ⟩
  · intro k hk Z hz
    rw [hψ, hhi k hk Z hz, Complex.ofReal_zero, zero_mul]
  · intro i
    simp [hψ, he i i rfl, Complex.I_ne_zero]
  · intro i j hij
    have h : f ⁅X j, Y i⁆ = 0 := by
      rcases (ho hij.le).eq_or_lt with eq | lt
      · rw [he j i eq.symm, ite_eq_right hij.ne']
      · apply hhi (w j + (1 - w i)) (by omega)
        rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]
    rw [hψ, h, Complex.ofReal_zero, zero_mul]
  · intro i
    rw [hψ]
    exact hder (X i) (a i) (fun _ => rfl)

/-- The generic character gives ordered infinitesimal equations on the
whole conjugated nilradical, with brackets dual on each positive degree. -/
theorem jacquetGradingExistence : JacquetGradingExistence.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R B P U c χ hc
  have hclosed : IsClosed (U : Set G) := by
    have he : (U : Set G) = (fun g => c.long⁻¹ * g * c.long) ⁻¹'
        (B.nilradicalSubgroup : Set G) := by
      ext g
      change g ∈ U ↔ c.long⁻¹ * g * c.long ∈ B.nilradicalSubgroup
      rw [← hc.radical, show c.long * (c.long⁻¹ * g * c.long) * c.long⁻¹ = g by group]
    rw [he]
    exact B.isClosed_nilradicalSubgroup.preimage (by fun_prop)
  obtain ⟨f, hfreq, hbr⟩ := R.subgroupCharacterDifferential U χ hclosed hc.continuous hc.unitary
  let A := R.adjoint c.long
  have hal (X Y : R.lieAlgebra) : A ⁅X,Y⁆ = ⁅A X, A Y⁆ := R.adjoint_lie _ _ _
  have hflow (Z : R.lieAlgebra) (hz : (Z : 𝔸) ∈ B.nilradical) (t : ℝ) :
      R.exp (t • A Z) ∈ U := by
    unfold A
    rw [← map_smul, R.exp_adjoint_apply, hc.radical]
    exact B.exp_mem_nilradicalSubgroup (B.nilradical.smul_mem t hz)
  have hexp (Z : R.lieAlgebra) (hz : (Z : 𝔸) ∈ B.nilradical) (n : U)
      (hn : (n : G) = c.long * R.exp Z * c.long⁻¹) :
      (χ n : ℂ) = Complex.exp (f (A Z) * Complex.I) := by
    let a : ℝ → U := fun t => ⟨_, hflow Z hz t⟩
    have ha : a 1 = n := Subtype.ext (by
      change R.exp ((1 : ℝ) • R.adjoint c.long Z) = _
      rw [one_smul, R.exp_adjoint_apply, hn])
    simpa only [ha, Complex.ofReal_one, one_mul] using (hfreq (A Z) a (fun _ => rfl)).1 1
  let F := f.comp A.toLinearMap
  have hg (i : B.simpleRestrictedRoots) : ∃ X : R.lieAlgebra,
      (X : 𝔸) ∈ B.rootSpace i.val ∧ F X ≠ 0 := by
    obtain ⟨X, hx, n, hn, hne⟩ := hc.generic _ i.property
    refine ⟨X, hx, fun h => hne (Units.ext ?_)⟩
    change f (A X) = 0 at h
    rw [hexp X (B.rootSpace_le_nilradical i.property.1 hx) n hn, h,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, Units.val_one]
  have hb (X Y : R.lieAlgebra) (hx : (X : 𝔸) ∈ B.nilradical) (hy : (Y : 𝔸) ∈ B.nilradical) :
      F ⁅X,Y⁆ = 0 := by
    change f (A ⁅X,Y⁆) = 0
    rw [hal]
    exact hbr _ _ (hflow X hx) (hflow Y hy)
  obtain ⟨d, hd⟩ := (B.simpleRootCoordinates hc.minimal).surjective (fun _ => 1)
  have hd' (i : B.simpleRestrictedRoots) : i.val d.val = 1 := congrFun hd i
  let D : R.lieAlgebra := ⟨d.val, B.splitPart_le d.val.property⟩
  obtain ⟨hpos, hhi, hp⟩ := ParabolicPair.principalBracketPairing B hc.minimal F hg hb d hd'
  have eq (X : R.lieAlgebra) (t : ℝ) : ⁅A D, A X⁆ = t • A X ↔ ⁅D,X⁆ = t • X := by
    rw [← hal, ← map_smul, A.injective.eq_iff]
  have hgrade : ∃ g : JacquetGrading R χ, g.D = A D ∧
      ∀ X : R.lieAlgebra, g.ψ X = f X * Complex.I := by
    refine ordered_jacquet_grading χ f (A D) ?_ (fun X a ha => (hfreq X a ha).2) ?_ ?_
    · intro k hk Z hz
      obtain ⟨X, rfl⟩ := A.surjective Z
      exact hflow _ (hpos k hk X ((eq _ _).mp hz))
    · intro k hk Z hz
      obtain ⟨X, rfl⟩ := A.surjective Z
      exact hhi k hk X ((eq _ _).mp hz)
    · intro k hk Z hz hn
      obtain ⟨X, rfl⟩ := A.surjective Z
      obtain ⟨Y, hy, hne⟩ := hp k hk X ((eq _ _).mp hz) (fun h => hn (by rw [h, map_zero]))
      exact ⟨A Y, (eq _ _).mpr hy, by rw [← hal]; exact hne⟩
  obtain ⟨g, he, hψ⟩ := hgrade
  refine ⟨g, fun Z hz => ⟨?_, fun n hn => by rw [hψ]; exact hexp Z hz n hn⟩⟩
  let V := (Submodule.span ℝ (Set.range g.X)).comap A.toLinearMap
  refine positive_span B d.val hd' V ?_ hz
  intro k hk X hx
  have hX : ⁅g.D, A X⁆ = (k : ℝ) • A X := he.symm ▸ (eq _ _).mpr hx
  exact Submodule.span_mono (Set.image_subset_range _ _) (g.span k hk _ hX)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
