import Langlands.Endoscopy.Weighted.HyperspecialClassSupport
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizer
import Langlands.Endoscopy.Weighted.SurvivingClassLabels
import Langlands.Endoscopy.Weighted.DiagramDescentFamily

/-! # Rational matching classes supported on the hyperspecial coset -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy CharZeroLocalField
open scoped ValuativeRel GeometricLie CategoryTheory.MonObj

universe u v w t e l a b d

/-- The rational representatives on the Lie side may be chosen independently
at every twist. The set at a twist with no rational points is empty. -/
def RepresentsTwistedLieClasses {G : Type u} [Group G] {𝔤 : Type l} [MulAction G 𝔤]
    (Γ : Type w) [Group Γ] [MulAction Γ 𝔤] {R : Type v} [Group R]
    (j : R →* G) (N : Subgroup G) (Z₀ : 𝔤) {Y : Type d} (t : Y → G) (S : Y → Set 𝔤) : Prop :=
  let W := fun y => transportedClass Γ (lieOrbit N Z₀) (t y)
  (∀ y, S y ⊆ W y) ∧
  (∀ y, ∀ Z ∈ W y, ∃ Z' ∈ S y, ∃ n ∈ rationalConjugate j N (t y), n • Z' = Z) ∧
  (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ n ∈ rationalConjugate j N (t y), n • Z = Z' → Z = Z')

/-- For a regular row presented by a geometric class, form the entire
family of pairs, restrict to the twists meeting the integral coset and
compute the multiplicity of every label reached by the restriction. -/
def HyperspecialMatchingStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (P : InducedRegular.{u,v,w,t,e,l} F) (r : P.L.rows.regular)
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    let j := twistRationalMap F G
    let 𝔤 := Additive (lieKernel G (SeparableClosure F))
    ∀ {X : Type a} [MulAction Γ X] {B : TwistedSpace (G.affinePoints A) X}
      {T : HyperspecialTwistData M B} (L : RationalLevi P T)
      {Y : Type d} (t : Y → G.affinePoints A)
      (exp : 𝔤 → G.affinePoints A) (V : Set 𝔤) (Z₀ : 𝔤),
    (∀ (σ : Γ) g x, σ • B.left g x = B.left (σ • g) (σ • x)) →
    (∀ (σ : Γ) x g, σ • B.right x g = B.right (σ • x) (σ • g)) →
    (∀ σ : Γ, σ • T.origin = T.origin) →
    TwistRepresentatives Γ ⊤ T.I t →
    (∀ g : G.affinePoints A, ∀ Z ∈ V, g • Z ∈ V) →
    (∀ g : G.affinePoints A, ∀ Z ∈ V, exp (g • Z) = g * exp Z * g⁻¹) →
    (∀ σ : Γ, ∀ Z ∈ V, σ • exp Z = exp (σ • Z)) →
    Set.InjOn exp V → Z₀ ∈ V → exp Z₀ ∈ T.N →
    (∀ σ : Γ, ∃ n ∈ T.N, σ • Z₀ = n • Z₀) →
    let δ₀ := B.left (exp Z₀) T.base
    B.centralizer δ₀ ≤ T.I →
    HasAllRoots (MulAction.stabilizer (G.affinePoints A) Z₀ ⊓ T.N) →
    P.locus r = L.point '' rationalGeometricClass B Γ ⊤ δ₀ →
    (∀ k, ∃ δ ∈ twistedCoset B j.range T.origin, ∃ C,
      L.point δ = (P.sums r).δ k ∧ IsGeometricTorusPart B δ C ∧
      (P.sums r).connected k = (C.comap j).map L.f) →
    ∀ {H : Type b} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (i : P.R.G →* H) (k : P.R.X → H), Nonempty (AmbientUnitPosition P i k) →
    (∀ y ∈ twistLocus Γ ⊤ T.I, ∃ m : ℕ, 0 < m ∧ (residueChar F).Coprime m ∧
      k (L.point (B.conj y⁻¹ T.base)) ^ m = 1) →
    (∀ u, j u ∈ exp '' V → IsTopUnipotent (residueChar F) (L.f u)) →
    let survives := fun y => twistSurvives Γ B ⊤ T.base T.unit (t y)
    let h := Nat.card {y // survives y}
    let I := fun y => rationalTwistSubgroup j T.I (t y)
    let N := fun y => rationalTwistSubgroup j T.N (t y)
    Finite {y // survives y} ∧
    (T.base ∈ T.unit → Nonempty {y // survives y}) ∧
    (IsEmpty {y // survives y} → ∀ δ ∈ P.locus r, ∀ g, P.R.space.conj g δ ∉ P.R.coset) ∧
    (∃ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S) ∧
    ∀ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S →
    let Ξ := {q : Y × 𝔤 // q.2 ∈ S q.1}
    let ϕ : Ξ → X := fun q => descentPoint B exp T.base (t q.1.1) q.1.2
    let ψ : Ξ → P.R.X := L.point ∘ ϕ
    DescentFamily B j.range (fun q => q.1.1) ϕ (fun y => (I y).map j) (fun y => (N y).map j) ∧
    (∀ q, ψ q ∈ P.locus r) ∧
    (∀ δ ∈ P.locus r, ∃ q, P.R.space.IsConjugate P.M δ (ψ q)) ∧
    (∀ q g, P.R.space.conj g (ψ q) ∈ P.R.coset → survives q.1.1) ∧
    (Nonempty {y // survives y} →
      Nonempty (Fin h ≃ {y // survives y}) ∧
      ∀ z : Fin h ≃ {y // survives y},
        let fibres := fun y => {q : Ξ // q.1.1 = (z y).val}
        ∃ D : SurvivingClasses P r fibres,
          (∀ y, D.I y = (I (z y).val).map L.f ∧ D.N y = (N (z y).val).map L.f) ∧
          (∀ q, D.ϕ q = ψ q.2.val) ∧ (∀ y, Finite (fibres y)) ∧
          ∀ k, k ∈ Set.range D.label →
            let m := ((P.sums r).connected k).relIndex
              (P.R.space.centralizer ((P.sums r).δ k))
            Nat.card {q // D.label q = k} * m = h ∧ Nat.card {q // D.label q = k} = h / m)


end Langlands.Endoscopy.Weighted.Unramified
