import Langlands.Endoscopy.Weighted.OrdinaryAmbientCenter
import Langlands.Endoscopy.Weighted.LieTransporterComparison
import Langlands.Endoscopy.Weighted.LocalCompletedOrbits

/-! # The sign of the ordinary local class under geometric Frobenius -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie LocalDuality GroupTheory Ngo.Counting Nonstandard Representation
open scoped CategoryTheory.MonObj ValuativeRel RationalLie GeometricLie

universe u v w r
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] LocalLieFamily.upperAffine

variable {F L : Type u} [Field F] [Field L] [Algebra F L]

namespace GeometricLie

/-- For inverse transporters the defect becomes the usual coboundary of the
forward transporter on coefficient points. -/
theorem defect_coeff {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (τ : Gal(L/F)) (g : rationalPoints (baseChanged F L G)) (a : upperPoints L T)
    (h : upperMap L i a = g / rationalConjugate F L G τ g) :
    (baseChangeCoeffEquiv F L G g⁻¹)⁻¹ * (τ • baseChangeCoeffEquiv F L G g⁻¹) =
      baseChangeCoeffEquiv F L T.toGrp a ≫ i.hom.hom := by
  refine Eq.trans ?_ (baseChangeCoeffEquiv_map F L i a)
  change _ = baseChangeCoeffEquiv F L G (upperMap L i a)
  rw [h, map_div, baseChangeCoeffEquiv_rationalConjugate, map_inv, inv_inv, smul_inv', div_eq_mul_inv]
  rfl

end GeometricLie

namespace LocalLieFamily.OrdinaryChart

variable [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    (A : OrdinaryChart U b X)

local notation "K" => SeparableClosure F

/-- Positive Galois class of the given Levi representative. -/
def galoisClass (c : LeviClasses (U.y b)) : TorusH1 F K A.T :=
  classInvariant K C.M (U.y b) A.j A.hj (U.orbit b).A c

theorem represents_galoisClass (c : LeviClasses (U.y b)) :
    RepresentsClass A.ambient (ambientTransporter C.i (U.y b) (U.orbit b).A c) (A.galoisClass c) := by
  intro z hz he
  apply Subtype.ext
  rw [galoisClass, classInvariant_repr A.j A.hj (U.orbit b).A c _ ((U.orbit b).A.class_repr c)]
  exact congrArg (Quotient.mk _) (A.cocycle_eq c z he)

/-- The cocharacter class supplied by geometric Frobenius is the negative
of the ordinary class for every rational representative. -/
theorem defect_index {P : Type r} [CommGroup P] {τ : Gal(L/F)} {s : P ≃* P}
    {φ : rationalPoints (baseChanged F L A.T.toGrp) →* P}
    {d : TorusH1 F K A.T ≃* CommGroup.torsion (GroupTheory.TwistCoinvariants s)}
    {m : GroupTheory.TwistCoinvariants s ≃* Multiplicative (torusAction F K A.T).Coinvariants}
    (ha : AgreesOnTransporters F K L τ A.T s φ d)
    (hc : IsTwistCharacterComparison F K A.T s d m)
    (c : LeviClasses (U.y b)) (g : rationalPoints (baseChanged F L C.G)) (a : upperPoints L A.T)
    (hg : g⁻¹ • RationalLie.extend L (U.ambientBaseVector b) =
      RationalLie.extend L (G := C.G) ((U.family.data b).point c))
    (he : upperMap L A.ambient a = g / rationalConjugate F L C.G τ g) :
    m (GroupTheory.twistClass s (φ a)) = (Multiplicative.ofAdd (A.index c))⁻¹ := by
  have ht := compare_lie A.ambient ha (U.ambientBaseVector b) ((U.family.data b).point c)
    A.ambient_represents _ _ _ (A.represents_galoisClass c) (U.ambientBase_transport b c)
    ((upper_smul_iff L _ _ g⁻¹).mp hg) a (defect_coeff A.ambient τ g a he)
  obtain ⟨d', ⟨hd', hsign, _⟩, _⟩ := hc.1
  have eq : d' = A.d := (torusDuality F K A.T A.hm.1).1.2.2.1.unique hd' A.hd
  rw [← ht, hsign, eq]
  rfl

end LocalLieFamily.OrdinaryChart
end Langlands.Endoscopy.Weighted
