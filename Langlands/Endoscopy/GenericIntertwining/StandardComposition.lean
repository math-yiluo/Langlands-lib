import Langlands.Endoscopy.GenericIntertwining.StandardStep

/-! # Transport of composition through the three changes of model -/

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.LiftProduct

open MeasureTheory QuotientIntegration WeylProductCoordinates
open Aubert.General Plancherel Plancherel.StandardIntertwining
open scoped NNReal ENNReal

universe u v v'

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} (p : LiftProduct a b w)
    {P U Q N : Subgroup G}
    (h : IsSemidirectDecomposition P E.M U) (hU : IsClosed (U : Set G))
    (h' : IsSemidirectDecomposition Q E.M N) (hN : IsClosed (N : Set G))
    (hP : ∀ x : G, x ∈ D.P ↔ a.rep * x * a.rep⁻¹ ∈ P)
    (hu : ∀ x : G, x ∈ D.N ↔ a.rep * x * a.rep⁻¹ ∈ U)
    (hQ : ∀ x : G, x ∈ Q ↔ b.rep * x * b.rep⁻¹ ∈ F.P)
    (hn : ∀ x : G, x ∈ N ↔ b.rep * x * b.rep⁻¹ ∈ F.N)

variable (δ : IsUnimodularModulus U hU) (δ' : IsUnimodularModulus N hN)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ D.M V} {A : SmoothRep.{0,u,v'} ℂ E.M}
    (e : (a.act π).Equiv A.representation)
    (δ₁ : IsUnimodularModulus E.N E.closed)
    (J₁ : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor E.split E.closed).obj A).representation)
    (J₂ : ((DynamicNormalization.leviTwistedInductionFunctor E.split E.closed).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A).representation)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor h hU).obj A).representation.IntertwiningMap
      ((DynamicNormalization.leviTwistedInductionFunctor h' hN).obj A).representation)
    (hp₁ : ∀ x : G, x ∈ E.P ↔ (Lift.unitShift E).conjugator.rep * x *
      (Lift.unitShift E).conjugator.rep⁻¹ ∈ E.P)
    (hn₁ : ∀ x : G, x ∈ E.N ↔ (Lift.unitShift E).conjugator.rep * x *
      (Lift.unitShift E).conjugator.rep⁻¹ ∈ E.N)

private theorem middle (f : D.sections π) :
    (Lift.unitShift E).conjugator.toLift.standardSource (π := a.act π) (A := A)
      E.split E.closed hp₁ hn₁ δ₁ (((Lift.unitShift E).identify (a.act π)).trans e)
      (a.fromStandard (π := π) (A := A) h hU hP hu δ δ₁ e J₁ f) =
    J₁ (a.standardSource (π := π) (A := A) h hU hP hu δ e f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let v := Induction.eval E.P (leviInflatedInducingRepresentation E.split E.closed A)
    (J₁ (a.standardSource (π := π) (A := A) h hU hP hu δ e f))
  change e.toLinearEquiv (e.toLinearEquiv.symm (v ((1 : G)⁻¹ * g))) = v g
  rw [inv_one, one_mul, LinearEquiv.apply_symm_apply]

/-- Transport a product through the middle Levi. The input maps can be
regular values of continued families. The only condition on the three
Haar scales is multiplicativity. -/
theorem returnStandard_comp (c₁ c₂ c : ℝ≥0) (hc : c = c₁ * c₂) (hJ : J = J₂.comp J₁) :
    p.returnStandard (π := π) (A := A) h hU h' hN hP hu hQ hn δ δ' e J c =
      (F.map (p.align π)).comp
        ((b.unitProduct.returnStandard (π := a.act π) (A := A) E.split E.closed h' hN hp₁ hn₁
          hQ hn δ₁ δ' (((Lift.unitShift E).identify (a.act π)).trans e) J₂ c₂).comp
          (((c₁ : ℝ) : ℂ) • a.fromStandard (π := π) (A := A) h hU hP hu δ δ₁ e J₁)) := by
  subst J
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let v := Induction.eval Q (leviInflatedInducingRepresentation h' hN A)
  let x := a.standardSource (π := π) (A := A) h hU hP hu δ e f
  let y := a.fromStandard (π := π) (A := A) h hU hP hu δ δ₁ e J₁ f
  let u := (Lift.unitShift E).conjugator.toLift.standardSource (π := a.act π) (A := A)
    E.split E.closed hp₁ hn₁ δ₁ (((Lift.unitShift E).identify (a.act π)).trans e)
  change p.correction π (((c : ℝ) : ℂ) • e.symm (v (J₂ (J₁ x)) (b.rep⁻¹ * g))) =
    p.correction π (b.unitProduct.correction (a.act π) (((c₂ : ℝ) : ℂ) •
      e.symm (v (J₂ (u (((c₁ : ℝ) : ℂ) • y))) (b.rep⁻¹ * g))))
  have hm : u y = J₁ x := middle h hU hP hu δ e δ₁ J₁ hp₁ hn₁ f
  rw [b.unitProduct.correction_one _ rfl, map_smul u, hm, map_smul J₂]
  change p.correction π (((c : ℝ) : ℂ) • e.symm (v (J₂ (J₁ x)) (b.rep⁻¹ * g))) =
    p.correction π (((c₂ : ℝ) : ℂ) • e.symm (((c₁ : ℝ) : ℂ) • v (J₂ (J₁ x)) (b.rep⁻¹ * g)))
  rw [map_smul e.symm, smul_smul, hc, NNReal.coe_mul, Complex.ofReal_mul,
    mul_comm ((c₂ : ℝ) : ℂ)]

end Langlands.Endoscopy.GenericIntertwining.LiftProduct

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicOppositeCanonicalScalar
open StandardIntertwining OrderedSubgroupFactorization QuotientIntegration
open Aubert.General Induction HarmonicAnalysis

universe u v v'

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  dynamicOppositeCanonicalScalarSecondCountableTopology
  dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

namespace CompactModel

variable (C : CompactModel i) (b : Lift (datum ψ) (datum ξ))
    (h₂ : Dynamic.centralizer (moved ξ b.rep⁻¹) = Dynamic.centralizer ψ)
    [MeasurableSpace k] (μ₀ : AdditiveHaarMeasure k)
    (A : SmoothRep.{0,u,v'} ℂ (levi ψ))
    {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (datum ψ).M V}
    (ε : σ.Equiv A.representation)
    (J₂ : ((DynamicNormalization.leviTwistedInductionFunctor
      (datum ψ).split (datum ψ).closed).obj A).representation.IntertwiningMap
        ((DynamicNormalization.leviTwistedInductionFunctor
          (commonDecomposition ψ (moved ξ b.rep⁻¹) h₂) (radical_isClosed (moved ξ b.rep⁻¹))).obj A).representation)

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace k] in
private theorem trivial_moved : moved ψ (Lift.unitShift (datum ψ)).conjugator.rep = ψ := by
  change moved ψ 1 = ψ
  simp only [moved, innerIso_one_hom, Category.comp_id]

/-- Return the second operator from the middle Levi with the trivial
source translation. -/
def secondStandard : ((datum ψ).ind σ).IntertwiningMap ((datum ξ).ind (b.act σ)) :=
  C.returnStandard (Lift.unitShift (datum ψ)).conjugator.toLift b b.unitProduct
    h₂ rfl rfl μ₀ A (((Lift.unitShift (datum ψ)).identify σ).trans ε) J₂ trivial_moved

variable (a : Lift (datum χ) (datum ψ)) {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    (ht₀ : OnTorus i (moved χ a.rep)) (ht₁ : OnTorus i ψ)
    {π : Representation ℂ (datum χ).M V} (e : (a.act π).Equiv A.representation)
    (J₁ : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ht₀ ht₁))
      (radical_isClosed (moved χ a.rep))).obj A).representation.IntertwiningMap
        ((DynamicNormalization.leviTwistedInductionFunctor
          (datum ψ).split (datum ψ).closed).obj A).representation)
    (J : ((DynamicNormalization.leviTwistedInductionFunctor
      (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ht₀ ht₁))
      (radical_isClosed (moved χ a.rep))).obj A).representation.IntertwiningMap
        ((DynamicNormalization.leviTwistedInductionFunctor
          (commonDecomposition ψ (moved ξ b.rep⁻¹) h₂) (radical_isClosed (moved ξ b.rep⁻¹))).obj A).representation)

/-- The inversion dimensions give exactly the required multiplicativity
for the scalar Haar measure, regardless of its normalization. -/
theorem returnStandard_comp (hd : inversionDimension w = inversionDimension a + inversionDimension b)
    (hJ : J = J₂.comp J₁) :
    C.returnStandard a b p h₂ rfl (centralizer_eq C.level a ht₀ ht₁) μ₀ A e J rfl =
      ((datum ξ).map (p.align π)).comp ((C.secondStandard b h₂ μ₀ A e J₂).comp
        (C.weylStandard a ht₀ ht₁ A e μ₀ J₁)) := by
  refine LiftProduct.returnStandard_comp (π := π) (A := A) p
    (commonDecomposition ψ (moved χ a.rep) (centralizer_eq C.level a ht₀ ht₁))
    (radical_isClosed (moved χ a.rep))
    (commonDecomposition ψ (moved ξ b.rep⁻¹) h₂) (radical_isClosed (moved ξ b.rep⁻¹))
    _ _ _ _ (radical_unimodular (moved χ a.rep) C.level.reductive)
    (radical_unimodular (moved ξ b.rep⁻¹) C.level.reductive) e
    (radical_unimodular ψ C.level.reductive) J₁ J₂ J _ _
    (μ₀.measure (𝒪[k] : Set k) ^ inversionDimension a).toNNReal
    (μ₀.measure (𝒪[k] : Set k) ^ inversionDimension b).toNNReal
    (μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w).toNNReal ?_ hJ
  rw [hd, pow_add, ENNReal.toNNReal_mul]

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
