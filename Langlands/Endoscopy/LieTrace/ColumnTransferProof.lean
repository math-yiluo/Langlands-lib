import Langlands.Endoscopy.LieTrace.ColumnTransfer
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! Weighted sums, restriction to bounded families, and the cutoff of a matching test. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v

namespace OrbitalRows
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {I : Type v}
  (A : OrbitalRows G I) (B : OrbitalRows H I)

/-- First restrict to all the points occurring in `s`, then form the row sums. -/
def combine (s : Set I) : (A.points s → ℂ) →ₗ[ℂ] (s → ℂ) where
  toFun f i := ∑ j, A.weight i.val j *
    f ⟨A.point i.val j, i.val, i.property, j, rfl⟩
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem bounded_image (P : Kernel G ψ) (hp : HasColumnSpan P) (s : Set I)
    (hb : BoundedOrbits G (A.points s)) :
    Set.range (fun f => fun i : s => A.values P f i.val) =
      (Submodule.span ℂ ((fun z => fun i : s => A.column P z i.val) '' {z | Regular G z}) :
        Set (s → ℂ)) := by
  have e := congrArg (Set.image (A.combine s)) (hp _ hb)
  rw [← Set.range_comp, ← Submodule.map_coe, Submodule.map_span, Set.image_image] at e
  exact e

theorem matches_on (P : Kernel G ψ) (Q : Kernel H ψ) (hp : HasColumnSpan P)
    (hq : HasColumnSpan Q) (hc : A.Compares B P Q) (s : Set I)
    (ha : BoundedOrbits G (A.points s)) (hb : BoundedOrbits H (B.points s))
    (f : SchwartzBruhat (Space G)) :
    ∃ h, ∀ i ∈ s, A.values P f i = B.values Q h i := by
  let r : (I → ℂ) →ₗ[ℂ] (s → ℂ) := LinearMap.funLeft ℂ ℂ (fun i : s => i.val)
  have le : Submodule.span ℂ (A.column P '' {z | Regular G z}) ≤
      Submodule.span ℂ (B.column Q '' {w | Regular H w}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hc z hz
  have hs := Submodule.map_mono (f := r) le
  rw [Submodule.map_span, Submodule.map_span, Set.image_image, Set.image_image] at hs
  have hm : (fun i : s => A.values P f i.val) ∈
      Set.range (fun h => fun i : s => B.values Q h i.val) := by
    rw [B.bounded_image Q hq s hb]
    apply hs
    have h : (fun i : s => A.values P f i.val) ∈
        Set.range (fun g => fun i : s => A.values P g i.val) := ⟨f, rfl⟩
    rw [A.bounded_image P hp s ha] at h
    exact h
  obtain ⟨h, e⟩ := hm
  exact ⟨h, fun i hi => (congrFun e ⟨i, hi⟩).symm⟩

theorem J_congr (P : Kernel G ψ) (x : Space G) (f h : SchwartzBruhat (Space G))
    (e : ∀ g : rationalPoints G, f.val (g • x) = h.val (g • x)) :
    P.J x f = P.J x h := by
  have he : ActionOrbital.orbitFunction (rationalPoints G) x f.val =
      ActionOrbital.orbitFunction (rationalPoints G) x h.val := by
    funext q
    refine Quotient.inductionOn q fun g => ?_
    exact e g⁻¹
  simp only [Kernel.J, ActionOrbital.orbitalIntegral, he]

theorem J_zero (P : Kernel G ψ) (x : Space G) (f : SchwartzBruhat (Space G))
    (e : ∀ g : rationalPoints G, f.val (g • x) = 0) : P.J x f = 0 := by
  have he : ActionOrbital.orbitFunction (rationalPoints G) x f.val = fun _ => (0 : ℂ) := by
    funext q
    refine Quotient.inductionOn q fun g => ?_
    exact e g⁻¹
  simp [Kernel.J, ActionOrbital.orbitalIntegral, he]

end OrbitalRows

theorem columnTransfer : ColumnTransferStatement.{u,v} := by
  intro F _ _ _ _ G H _ _ _ _ ψ I P Q A B hp hq hc hu f
  obtain ⟨s, U, hU, ha, hb, hk, hs⟩ := hu _ (Hecke.TestFunction.isCompact_support f)
  obtain ⟨h, he⟩ := A.matches_on B P Q hp hq hc s ha hb f
  refine ⟨SchwartzBruhat.cutoffFun hU h, ?_⟩
  funext i
  by_cases hi : i ∈ s
  · rw [he i hi]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (_ * ·)
    apply OrbitalRows.J_congr
    intro g
    exact (Set.indicator_of_mem ((hs i j g).mpr hi) h.val).symm
  · have h₁ : ∀ j, P.J (A.point i j) f = 0 := by
      intro j
      apply OrbitalRows.J_zero
      intro g
      exact not_ne_iff.mp (fun hn => hi (hk i j g hn))
    have h₂ : ∀ j, Q.J (B.point i j) (SchwartzBruhat.cutoffFun hU h) = 0 := by
      intro j
      apply OrbitalRows.J_zero
      intro g
      exact Set.indicator_of_notMem (mt (hs i j g).mp hi) h.val
    simp [OrbitalRows.values, h₁, h₂]

end Langlands.Endoscopy.LieTrace
