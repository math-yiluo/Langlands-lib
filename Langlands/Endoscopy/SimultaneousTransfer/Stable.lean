import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] {H J : GroupScheme (Spec (CommRingCat.of F))}
  {θ : H ≅ H} {φ : J ≅ J} [TopologicalSpace F] [IsAffine H.X.left] [IsAffine J.X.left]

namespace Auxiliary
variable (E : Auxiliary θ φ)

/-- Locally constant tests transforming by the inverse central character and
supported over a compact set of the projected chart. -/
def testSpace (χ : rationalPoints E.C.toGrp →* ℂˣ) :
    Submodule ℂ (rationalPoints J → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    (∀ c p, f (E.includeCenter c * p) = ((χ c)⁻¹ : ℂˣ).val * f p) ∧
    ∃ K : Set (rationalPoints H), IsCompact K ∧ ∀ p, f p ≠ 0 → E.project p ∈ K}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, cf, K, hK, sf⟩ ⟨hg, cg, L, hL, sg⟩
    refine ⟨hf.comp₂ hg (· + ·), ?_, K ∪ L, hK.union hL, ?_⟩
    · intro c p
      simp only [Pi.add_apply, cf, cg, mul_add]
    · intro p hp
      by_cases h : f p = 0
      · exact Or.inr (sg p (by simpa [h] using hp))
      · exact Or.inl (sf p h)
  smul_mem' := by
    rintro a f ⟨hf, cf, K, hK, sf⟩
    refine ⟨hf.comp (a • ·), ?_, K, hK, ?_⟩
    · intro c p
      simp only [Pi.smul_apply, cf, smul_eq_mul, mul_left_comm a]
    · intro p hp
      exact sf p (fun h => hp (by simp [h]))

/-- The upstairs orbit on the quotient by the neutral centralizer downstairs. -/
def orbit (A : E.Action) (p : Regular φ) (P : E.Projection p) :
    LeftQuotient (neutralPoints P.i) → rationalPoints J :=
  descend _ (fun x => A.act x p.val) (fun z x => by
    have hz : A.act z.val p.val = p.val := by
      obtain ⟨y, hy⟩ := A.surjective z.val
      rw [← hy, A.lifted]
      exact P.fixes y (hy.symm ▸ z.property)
    rw [A.mul, hz])

/-- Pull back an auxiliary test along the orbit of a lift. -/
def restriction (χ : rationalPoints E.C.toGrp →* ℂˣ) (A : E.Action)
    (p : Regular φ) (P : E.Projection p) :
    E.testSpace χ →ₗ[ℂ] (LeftQuotient (neutralPoints P.i) → ℂ) where
  toFun f q := f.val (E.orbit A p P q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Auxiliary

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

/-- Choices of measures and central character for one auxiliary chart. -/
structure Stable (E : Auxiliary θ φ) where
  χ : rationalPoints E.C.toGrp →* ℂˣ
  continuous : Continuous (fun c => (χ c : ℂ))
  action : E.Action
  projection : ∀ p : Regular φ, E.Projection p
  dg : Measure (rationalPoints H)
  [haar : dg.IsHaarMeasure]
  measures : ∀ p : Regular φ, OrbitMeasure dg (neutralPoints (projection p).i)
  representatives : ∀ p : Regular φ, StableRepresentatives φ p

attribute [instance] Stable.haar

namespace Stable
variable {E : Auxiliary θ φ} (S : Stable E)

/-- Central translations and rational conjugations transport the chosen neutral measures. -/
def Coherent : Prop := ∀ (p q : Regular φ) (c : rationalPoints E.C.toGrp) (x : rationalPoints H),
  E.includeCenter c * S.action.act x p.val = q.val →
  ∃ e : neutralPoints (S.projection p).i ≃ₜ* neutralPoints (S.projection q).i,
    (∀ a, (e a).val = x⁻¹ * a.val * x) ∧ MeasurePreserving e (S.measures p).dh (S.measures q).dh

/-- Absolute convergence along every lifted regular orbit. -/
def Converges : Prop := ∀ (p : Regular φ) (f : E.testSpace S.χ),
  Integrable (E.restriction S.χ S.action p (S.projection p) f) (S.measures p).ν

/-- An individual auxiliary orbital integral with downstairs discriminant. -/
def normalized [IsAffineHom H.X.hom] (h : S.Converges) (p : Regular φ) :
    E.testSpace S.χ →ₗ[ℂ] ℂ :=
  sqrtDiscriminant θ (E.project p.val) • integrateForms (S.measures p).ν
    (E.restriction S.χ S.action p (S.projection p)) (h p)

/-- The stable orbital family, indexed by regular points upstairs. -/
def tests [IsAffineHom H.X.hom] (h : S.Converges) : Tests.{u,u} where
  Test := E.testSpace S.χ
  haar := measureFrame
  Index := Regular φ
  orbital p := ∑ q ∈ (S.representatives p).reps, S.normalized h q

end Stable

/-- Convergence on the auxiliary extension from properness downstairs. -/
def StableConvergenceStatement : Prop :=
  SemisimpleOrbitProperStatement.{u} → OrbitIntegrableStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : Stable E), S.Converges

/-- Stable sums are independent of representatives and transform by the inverse
character on a central translate of the entire geometric class. -/
def StableCovarianceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (E : Auxiliary θ φ) (S : Stable E), S.Coherent →
    ∀ (h : S.Converges) (p q : Regular φ) (c : rationalPoints E.C.toGrp),
      geometricConjugate φ (E.includeCenter c * p.val) q.val →
      ∀ (R : StableRepresentatives φ p) (T : StableRepresentatives φ q),
        (∑ t ∈ T.reps, S.normalized h t) =
          ((S.χ c)⁻¹ : ℂˣ).val • (∑ r ∈ R.reps, S.normalized h r)

end Langlands.Endoscopy.SimultaneousTransfer
