import Langlands.Endoscopy.Cover.Torus
import Langlands.Endoscopy.Cover.EndoscopicSL2
import Langlands.Endoscopy.Cover.EndoscopicSL2DescentProof
import Langlands.Endoscopy.EllipticSL2.CoverTopology

/-! # Kaletha's cover of the quadratic torus in SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open GroupScheme EllipticSL2 Data.SL2EllipticTorus LocalDuality
open scoped Classical _root_.CategoryTheory.MonObj

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

/-- Evaluation at the cocharacter with coordinate one at the embedding `τ`. -/
def scalarCocycle {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K) :
    TwoCocycle (torusAction F K (schemeTorus d)) →*
      ((K ≃ₐ[F] K) × (K ≃ₐ[F] K) → ℂˣ) where
  toFun t p := dualCoordinate F (Extension d) K (QuadraticAlgebra.finrank_eq_two d 0) τ
    (TwoCocycle.eval _ t p)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The scalar form of the normalized cocycle equation with quadratic action. -/
def IsQuadraticCocycle {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)
    (f : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → ℂˣ) : Prop :=
  IsLocallyConstant f ∧ (∀ s, f (1, s) = 1) ∧ (∀ s, f (s, 1) = 1) ∧
    ∀ s r u, f (s, r) * f (s * r, u) =
      (if s.toAlgHom.comp τ = τ then f (r, u) else (f (r, u))⁻¹) * f (s, r * u)

/-- The pseudo-fundamental group, the Galois form of the pinned L-embedding,
    the split cover and its continuous genuine characters in rank one. -/
def SL2Statement : Prop :=
  ∀ (F K : Type) [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
    [Field K] [Algebra F K] [IsSepClosure F K] [IsSepClosed K]
    (d : F) [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K),
    let h₂ : Module.finrank F (Extension d) = 2 := by apply QuadraticAlgebra.finrank_eq_two
    let q := ContinuousMonoidHom.id (K ≃ₐ[F] K)
    let D := quadraticDatum τ q denseRange_id h₂
    let T := schemeTorus d
    let hT : IsTorus T.toGrp := WeilGm.normOne_isTorus_of_finite_separable F (Extension d)
    let ρ := torusAction F K T
    Function.Injective (scalarCocycle τ) ∧
    (∀ f, f ∈ (scalarCocycle τ).range ↔ IsQuadraticCocycle τ f) ∧
    (∃ e : PontryaginDual (TwoCocycle ρ) ≃ₜ*
        PseudoFundamental F K T.toGrp hT.isConnectedReductive_of_fieldSplitting,
      ∀ κ, e κ = torusKernelMap F K T hT κ) ∧
    (∃ (b : ℂˣ) (j : TorusLGroup (1 : TwoCocycle ρ) ≃ₜ* D.group),
      ∀ x, (j x).val = (torus (dualCoordinate F (Extension d) K h₂ τ
        (AnalyticDual.character ρ x.left)) *
          (if x.right.toAlgHom.comp τ = τ then 1 else reflection b), x.right)) ∧
    (∀ a c, corootWord a c = torus (c ^ 2)) ∧
    (∃ i : orbitPullback d 2 ≃* rootCover d,
      ∀ p, (i p).val = (rationalTorusEquiv d p.val.1, p.val.2)) ∧
    ∀ hl : LocalClasses d,
      (∃ s : rootCover d ≃ₜ* Torus d × rootsOfUnity 2 ℂ,
        (∀ x, s x = coverCoordinates hl x) ∧ ∀ z, s (rootSection d z) = (z, 1)) ∧
      ∃ e : (Torus d →ₜ* ℂˣ) ≃ GenuineCharacter (coverInclusion hl),
        ∀ θ x, (e θ).val x = θ (rootProjection d x) * liftSign hl x

end Langlands.Endoscopy.Cover.EndoscopicSL2
