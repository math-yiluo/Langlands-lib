import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.Endoscopy.Weighted.OrbitTransport

/-! # Transport of the descended character through a morphism of tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Principal LocalDuality TwistedConjugacy StableOrbit
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]

/-- The geometric torus underlying the abstract stabilizer coefficients. -/
structure OrbitTorus (F K : Type u) [Field F] [Field K] [Algebra F K]
    (A : Type*) [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  torus : IsTorus T.toGrp
  points : A ≃* affinePoints T.toGrp (CommAlgCat.of F K)
  action : ∀ (σ : K ≃ₐ[F] K) a, points (σ • a) = σ • points a

namespace OrbitTorus

variable (B : OrbitTorus F K A T)

/-- Use the positive pairing on the descended fixed dual point. -/
def pairing : fixedDual (torusAction F K T) →*
    LocallyConstantH1 (K ≃ₐ[F] K) A →* ℂˣ where
  toFun s := (descendedTate F K T B.torus s).comp
    (mapContinuousH1Hom B.points.toMonoidHom B.action)
  map_one' := by ext y; simp
  map_mul' s t := by ext y; simp

variable {S S' Y Y' : Type*} [Group S] [Group S']
  [MulDistribMulAction (K ≃ₐ[F] K) S] [MulDistribMulAction (K ≃ₐ[F] K) S']
  [MulAction (K ≃ₐ[F] K) Y] [MulAction S Y] [SMulDistribClass (K ≃ₐ[F] K) S Y]
  [MulAction (K ≃ₐ[F] K) Y'] [MulAction S' Y'] [SMulDistribClass (K ≃ₐ[F] K) S' Y']
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) Y} {x' : MulAction.fixedPoints (K ≃ₐ[F] K) Y'}
  {d : LieOrbitFactor S x A} {d' : LieOrbitFactor S' x' (affinePoints U.toGrp (CommAlgCat.of F K))}
  (τ : LieOrbitFactor.Transport d d') (f : T ⟶ U)

/-- The torus morphism acts on the stabilizer as the given orbit map. -/
def Realizes : Prop :=
  ∀ a : isotropy S x, affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
    (CommAlgCat.of F K) (B.points (d.e a)) = d'.e (τ.stabilizer a)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
theorem cohomology (hf : B.Realizes τ f) (c : LocallyConstantH1 (K ≃ₐ[F] K) A) :
    torusH1Map F K f (mapContinuousH1Hom B.points.toMonoidHom B.action c) =
      mapContinuousH1Hom τ.coeff τ.coeff_action c := by
  obtain ⟨_, z, hz, rfl⟩ := c
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
    (CommAlgCat.of F K) (B.points (z.val σ)) = τ.coeff (z.val σ)
  obtain ⟨a, ha⟩ := d.e.surjective (z.val σ)
  rw [← ha, τ.coeff_apply]
  exact hf a

variable (hU : IsTorus U.toGrp) (s : fixedDual (torusAction F K T))
  (s' : fixedDual (torusAction F K U))

theorem pulls (hf : B.Realizes τ f) (hs : IsDualPullback F K f s s')
    (hχ : d.χ = B.pairing s) (hχ' : d'.χ = descendedTate F K U hU s') :
    τ.PullsCharacter := by
  unfold LieOrbitFactor.Transport.PullsCharacter
  rw [hχ, hχ']
  apply MonoidHom.ext
  intro c
  rw [MonoidHom.comp_apply, ← B.cohomology τ f hf c]
  symm
  exact torusCupDescent F K T U B.torus hU f s s' hs _ _ _
    ((descendedTate_eq_iff F K T B.torus s _ _).mp rfl)
    ((descendedTate_eq_iff F K U hU s' _ _).mp rfl)

variable {W V₀ V₁ V₀' V₁' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup V₀] [CommGroup V₁] [CommGroup V₀'] [CommGroup V₁']
  {C : TorusComplex (K ≃ₐ[F] K) V₀ V₁} {D : TorusComplex W V₀' V₁'}

/-- Obtain pullback directly from adjointness of the kernel and dual
    projection, evaluated at the Weil cycle. -/
theorem pulls_of_projection (hf : B.Realizes τ f) (hs : IsDualPullback F K f s s')
    (hχ' : d'.χ = descendedTate F K U hU s')
    (j : KernelTorusMap A C) (P : TorusComplex.Pairing C D)
    (a : torusActions W (geometricDual F K T))
    (h : ∀ b, (∀ w, a w b = b) → b ∈ fixedDual (torusAction F K T))
    (q : V₁' →* geometricDual F K T) (he : ∀ σ v, q (D.act₁ σ v) = a σ (q v))
    (hd : ∀ u, q (D.d u) = 1)
    (hn : TorusComplex.Natural j.classMap
      (TorusComplex.projection (B' := geometricDual F K T) D a q he hd)
      (ClassPairing.pairing h B.pairing) P)
    {z : (W → V₀') × V₁'} (hz : D.IsCycle z) (hχ : j.character P hz = d.χ)
    (hq : s.val = q z.2) : τ.PullsCharacter :=
  B.pulls τ f hU s s' hf hs
    (hχ.symm.trans (ClassPairing.restrict h B.pairing j P q he hd hn hz s hq)) hχ'

end OrbitTorus
end Langlands.Endoscopy.Weighted
