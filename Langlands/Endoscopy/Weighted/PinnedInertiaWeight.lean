import Langlands.Endoscopy.Weighted.CoverStabilizerIsogeny
import Langlands.Endoscopy.Weighted.TorusInertiaMass
import Langlands.Endoscopy.Weighted.PinnedTwistOrders
import Langlands.Endoscopy.Weighted.DiagramConjugateTorusProof
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # Inertia weights of the pinned twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open LocalGalois LocalGalois.Separable TorusIndex
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v e a b d s u l z a' b' i' j' k
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

theorem TorusIndex.torsionOrder_of_model {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group)
    (φ : Gal(SeparableClosure F/F)) : torsionOrder T φ = 1 := by
  apply torsionOrder_one T hT
  intro i χ
  have hi : i.val ∈ (inertiaFixedField F).fixingSubgroup := by
    rw [fixingSubgroup_inertiaFixedField]
    exact i.property
  exact WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup
    T (inertiaFixedField F) (DiagramConjugateTorus.split_unramified (T := T) Q hQ) hi χ

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital CharZeroLocalField
namespace CentralizerArrangement.CoverCells.Heights.Measures.ClassChart
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
  centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type e} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,e,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,l,0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {y : Fin n} {x : J y} (R : ClassChart B₀ y x) {D : Cv.TorusModel}
  {E : CoverReduction (Cv.πD ≫ Cv.d) C.model D.S} (hE : E.PowerData)

include hE in
theorem inertia_quotient (c : (B₀.R y).orbit x)
    (V : StabilizerTorus R.Y) (W : StabilizerTorus (X₀.image (label B₀ y x c)))
    {φ : Gal(SeparableClosure F/F)} (hφ : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    (V.order : ℂ) / ((LieSumData.compactOrder E.centerTorus E.torus : ℂ) * W.order) =
      (torsionOrder V.torus φ : ℂ) / torsionOrder W.torus φ := by
  have : CharZero F := T.charZero
  have : Smooth P.D.X.hom := Cv.isCover.isConnectedReductive.smooth
  obtain ⟨p,hp⟩ := D.exists_projection coverLieProjection
  have hx := chart_point B₀ y x R.r R.Y hp R.lifts c
  let f := hE.stabilizerIsogeny Cv.isCover hp V W
    (RefinedUnit.rep R.r (B₀.R y).π ((B₀.R y).X x) c).val⁻¹ hx
  have he := f.order_ratio V.maximal.1 E.torus W.maximal.1 hφ
  rw [torsionOrder_of_model E.centerTorus E.torus E.O E.reductive, Nat.cast_one, one_mul] at he
  exact he

end CentralizerArrangement.CoverCells.Heights.Measures.ClassChart

namespace Unramified
open CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}

namespace PinnedStandardFamily
variable (A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C)
  {φ : Gal(SeparableClosure U.F/U.F)}

namespace TwistTori
variable {A} {y : Fin A.n} (B : A.TwistTori y)

/-- The contribution to the average from the two inertia coinvariant kernels. -/
def inertiaWeight (φ : Gal(SeparableClosure U.F/U.F)) : ℂ :=
  (torsionOrder B.lower.torus φ : ℂ) / torsionOrder B.upper.torus φ

theorem weight_inertia (hφ : SepClosed.absoluteResidueHom U.F (SeparableClosure U.F) φ =
    Galois.FiniteField.arithmeticFrobenius 𝓀[U.F]) : B.weight = B.inertiaWeight φ := by
  let R := ((A.position y).shifted.geometry A.W.ω 1).chart B.c.1
  exact R.inertia_quotient B.power B.c.2 B.lower B.upper hφ

theorem inertia_independent (B' : A.TwistTori y) {ψ : Gal(SeparableClosure U.F/U.F)}
    (hφ : SepClosed.absoluteResidueHom U.F (SeparableClosure U.F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[U.F])
    (hψ : SepClosed.absoluteResidueHom U.F (SeparableClosure U.F) ψ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[U.F]) :
    B.inertiaWeight φ = B'.inertiaWeight ψ := by
  rw [← B.weight_inertia hφ, ← B'.weight_inertia hψ, B.independent B']

end TwistTori

theorem coefficient_inertia (T : ∀ y, A.TwistTori y)
    (hφ : SepClosed.absoluteResidueHom U.F (SeparableClosure U.F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[U.F]) :
    A.coefficient = (A.n : ℂ)⁻¹ * ∑ y, (T y).inertiaWeight φ := by
  rw [A.coefficient_orders T]
  simp only [TwistTori.weight_inertia _ hφ]

theorem transferred_inertia (T : ∀ y, A.TwistTori y)
    (hφ : SepClosed.absoluteResidueHom U.F (SeparableClosure U.F) φ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[U.F]) :
    (P.sums j).transferred = ((A.n : ℂ)⁻¹ * ∑ y, (T y).inertiaWeight φ) * C.ordinary := by
  rw [A.transferred, A.coefficient_inertia T hφ]

end PinnedStandardFamily
end Unramified
end Langlands.Endoscopy.Weighted
