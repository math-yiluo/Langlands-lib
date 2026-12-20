import Langlands.Endoscopy.Weighted.WeightedFacetIndependence
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation
import Langlands.Endoscopy.Weighted.LabelledTorusIndexProof
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof

/-! # Comparison of the ordinary sums of local Lie families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality GeometricLie
open scoped CategoryTheory.MonObj

universe i x y g r u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}

namespace LabelledChart

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {T' : CommGroupScheme (Spec (CommRingCat.of L))}
  (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l T')

theorem reconstructs : A.Reconstructs :=
  labelLatticeAction S ρ P.grading π.proj π₀ A.point l A.characters

include A B in
theorem equal_index [IsAffine T.X.left] [IsAffine T'.X.left]
    (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) :
    (torusPositive T hT).relIndex (Plancherel.rationalCommonNormKernel T.toGrp) =
      (torusPositive T' hT').relIndex (Plancherel.rationalCommonNormKernel T'.toGrp) :=
  (labelledTorusIndex S ρ P.grading π.proj π₀ A.point l A.characters hT hp
    P.matches_quotient A.label A.chart).1.trans
    (labelledTorusIndex S ρ Q.grading π'.proj π₀ B.point l B.characters hT' hp
      Q.matches_quotient B.label B.chart).1.symm

end LabelledChart

namespace LocalLieFamily

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
  {U : LocalLieFamily C e} {U' : LocalLieFamily C' e} {N : ℕ}

/-- Single-field hypotheses on a local family for the comparison of ordinary sums. -/
structure ComparisonData (U : LocalLieFamily C e) : Prop where
  integral : U.Integral
  standard : U.Standard
  quasiSplit : IsQuasiSplit C.M
  centralizer : WeylUnitCentralizerStatement _ C.P.toSplitPinning

variable (H : WeightedFacetIndependenceStatement.{i,x,y,g,r,u,v,w})
  (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
  (hU : U.ComparisonData) (hU' : U'.ComparisonData)
  (hg : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)

include H hF hL hU hU' hg hr

theorem compared_at_label {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    (hb : b.Integral) (hc : c.Integral)
    {X : ToralPoint D P.tame.tameField} {Y : ToralPoint D Q.tame.tameField}
    (hx : HasToralLabel P.grading.graded X l) (hy : HasToralLabel Q.grading.graded Y l)
    (A : U.OrdinaryChart b (P.tame.geometricPoint X))
    (B : U'.OrdinaryChart c (Q.tame.geometricPoint Y))
    {f : (U.family.data b).C → ℂ} {f' : (U'.family.data c).C → ℂ} {χ : D.Y → ℂ}
    (hf : A.Evaluates f χ) (hf' : B.Evaluates f' χ) :
    U.family.Compared U'.family (Nat.card k) b c f f' := by
  have ht := conjugateToralChart S ρ π.proj C.P C.L.weight
  have ht' := conjugateToralChart S ρ π'.proj C'.P C'.L.weight
  let Z := A.labelled ht hx
  let Z' := B.labelled ht' hy
  have hp := hg.weyl_unit hr ρ
  refine Z.compared Z' A.hm.1 B.hm.1 U.family U'.family b c A.index B.index
    Z.reconstructs Z'.reconstructs hp (Z.equal_index Z' A.hm.1 B.hm.1 hp)
    (hf.presents ht hx hF hU.quasiSplit) (hf'.presents ht' hy hL hU'.quasiSplit)
    (dim := C.specialDim) C.specialCount_pos ?_
  intro a a' z hz ha ha'
  have he := H P Q U U' hg hr hU.integral hU.standard hU'.integral hU'.standard
    hb hc hx hy A B a a' z hz ha ha'
  refine he.trans ?_
  rw [LieSumData.facetTerm_eq _ _ (hyperspecialMass_pos Nat.card_pos C'.specialCount_pos _),
    LieSumData.facetTerm_eq _ _ (hyperspecialMass_pos Nat.card_pos C.specialCount_pos _)]
  rfl

/-- Evaluate the ordinary character using a lift of the parameter *before*
projection. The same lift also presents the projected parameter. -/
theorem compared_projected {b : RegularParameter π σ M} {c : RegularParameter π' σ M}
    (hm : b.Matches P Q c) (hb : b.Integral) (hc : c.Integral)
    {p : RegularParameter π σ M → RegularParameter π ρ S}
    {q : RegularParameter π' σ M → RegularParameter π' ρ S}
    (hp : IsParameterProjection p) (hq : IsParameterProjection q)
    {f : (U.family.data (p b)).C → ℂ} {f' : (U'.family.data (q c)).C → ℂ} {χ : D.Y → ℂ}
    (hf : ∀ X, toralOrbit M X = b.val → ∀ A : U.OrdinaryChart (p b) X, A.Evaluates f χ)
    (hf' : ∀ Y, toralOrbit M Y = c.val → ∀ B : U'.OrdinaryChart (q c) Y, B.Evaluates f' χ) :
    U.family.Compared U'.family (Nat.card k) (p b) (q c) f f' := by
  obtain ⟨l, X, Y, hx, hy, hl, hl'⟩ := hm.common_lift
  obtain ⟨A⟩ := OrdinaryChart.nonempty U hU.centralizer (p b) _ (hp b _ hx)
  obtain ⟨B⟩ := OrdinaryChart.nonempty U' hU'.centralizer (q c) _ (hq c _ hy)
  exact compared_at_label H hF hL hU hU' hg hr ((hp.integral_iff b).mpr hb)
    ((hq.integral_iff c).mpr hc) hl hl' A B (hf _ hx A) (hf' _ hy B)

theorem compared_one {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    (hm : b.Matches P Q c) (hb : b.Integral) (hc : c.Integral) :
    U.family.Compared U'.family (Nat.card k) b c (fun _ => 1) (fun _ => 1) :=
  compared_projected H hF hL hU hU' hg hr hm hb hc (p := id) (q := id)
    (fun _ _ h => h) (fun _ _ h => h) (χ := fun _ => 1)
    (fun _ _ A => A.evaluates_one) (fun _ _ B => B.evaluates_one)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
