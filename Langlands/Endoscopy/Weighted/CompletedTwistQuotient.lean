import Langlands.Endoscopy.Weighted.OrdinaryTwistSign
import Langlands.Endoscopy.Weighted.PicardTwistProjection

/-! # Coinvariants of the completed torus and the ordinary class map -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie LocalDuality GroupTheory Ngo.Counting Nonstandard Representation
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary ValuativeRel
open scoped CategoryTheory.MonObj ValuativeRel RationalLie GeometricLie

universe u v w
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



namespace LocalLieFamily.OrdinaryChart
attribute [local instance] upperAffine
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    (A : OrdinaryChart U b X)
    (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F])

local notation "K" => SeparableClosure F
local notation "L" => CompletedField F
local notation "τ" => completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))

/-- Frobenius on the completed points of the ordinary torus. -/
def torusFrob : upperPoints L A.T ≃* upperPoints L A.T := rationalConjugate F L A.T.toGrp τ

/-- The defect of the chosen inverse transporter in the full torus. -/
def completedDefect (c : LeviClasses (U.y b)) : upperPoints L A.T :=
  ((U.completedTransport b A.ambient A.ambient_represents).chart Fr hFr).twist c

theorem completedDefect_eq (c : LeviClasses (U.y b)) :
    let g := (U.completedTransport b A.ambient A.ambient_represents).transporter c
    upperMap L A.ambient (A.completedDefect Fr hFr c) = g / rationalConjugate F L C.G τ g := by
  let Q := (U.completedTransport b A.ambient A.ambient_represents).chart Fr hFr
  exact (Q.exists_twist c).choose_spec.trans (LangSubgroup.defect_mk _ _)

include hFr in
theorem exists_twistEquiv :
    ∃ f : GroupTheory.TwistCoinvariants (A.torusFrob Fr) ≃*
        Multiplicative (torusAction F K A.T).Coinvariants,
      ∀ c, f (GroupTheory.twistClass (A.torusFrob Fr) (A.completedDefect Fr hFr c)) =
        (Multiplicative.ofAdd (A.index c))⁻¹ := by
  have h := completed_torus_twists Fr hFr A.T A.hm.1
  refine ⟨h.choose, fun c => h.choose_spec (A.completedDefect Fr hFr c) _ ?_⟩
  intro P _ s φ d m ha hc
  exact A.defect_index ha hc c _ (A.completedDefect Fr hFr c)
    ((U.completedTransport b A.ambient A.ambient_represents).transport c)
    (A.completedDefect_eq Fr hFr c)

/-- The chosen comparison for this chart and this geometric Frobenius. -/
def twistEquiv : GroupTheory.TwistCoinvariants (A.torusFrob Fr) ≃*
    Multiplicative (torusAction F K A.T).Coinvariants := (A.exists_twistEquiv Fr hFr).choose

theorem twistEquiv_defect (c : LeviClasses (U.y b)) :
    A.twistEquiv Fr hFr (GroupTheory.twistClass (A.torusFrob Fr) (A.completedDefect Fr hFr c)) =
      (Multiplicative.ofAdd (A.index c))⁻¹ :=
  (A.exists_twistEquiv Fr hFr).choose_spec c

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
