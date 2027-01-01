import Langlands.Global.AdelicDixmierMalliavin

noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CompactlySupported CategoryTheory.MonObj
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

/-- A finite sum of smooth convolution products in which the first factors
inherit all finite adelic left symmetries of the given test. -/
def KPFiniteInvariantFactorizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G)
    (f : AdelicGroupPoints F G → ℂ), IsAdelicTestFunction F G f →
    ∃ (n : ℕ) (u v : Fin n → C_c(AdelicGroupPoints F G, ℂ)),
      (∀ i, IsAdelicTestFunction F G (u i) ∧ IsAdelicTestFunction F G (v i)) ∧
      (∀ k : FiniteAdelicGroupPoints F G, (∀ x, f (ofFinite F G k * x) = f x) →
        ∀ i x, u i (ofFinite F G k * x) = u i x) ∧
      ∀ g, f g = ∑ i, ∫ a, u i a * star (v i (g⁻¹ * a))
        ∂(Measure.haar : Measure (AdelicGroupPoints F G))

end Langlands.KazhdanPatterson
