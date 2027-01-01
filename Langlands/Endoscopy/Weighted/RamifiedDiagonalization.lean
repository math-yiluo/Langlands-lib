import Langlands.Endoscopy.Weighted.RamifiedRootStage
import Langlands.Endoscopy.Weighted.SingleRootDefect
import Langlands.Endoscopy.Weighted.RootCoordinateDescent
import Langlands.Endoscopy.Weighted.UnramifiedDiagonalization
import Langlands.Endoscopy.Weighted.FacetOriginDescent

/-! # A common ramified stage for diagonalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable PrimeDescent
open Ngo RationalLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace ToralPoint.OnePair
variable (ht : OnePair F Z S i (1/2))
    (h : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z x))
    (hr : ∀ a ∈ S, ∀ b ∈ S, D.datum.reflectionPerm a b ∈ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val)
include ht h hr hw hz

theorem inertia_values {τ : Gal(Ω/F)} (hτ : τ ∈ separableInertia F) :
    (∀ x, Z x = τ (Z x)) ∨ (∀ x, Z (D.datum.reflection i x) = τ (Z x)) := by
  obtain ⟨θ, hc⟩ := RegularParameter.exists_correction hz τ
  have hm := hc.weyl
  rw [show π.proj τ = 1 from π.inertia hτ, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one, inv_one, mul_one] at hm
  rcases ht.inertia_cases h hr p hw hτ hm hc.values with he | he
  · exact Or.inl fun x => by rw [← hc.values, he]; rfl
  · exact Or.inr fun x => by rw [← he]; exact hc.values x

theorem inertia_square : Z (D.datum.root i) ^ 2 ∈ inertiaFixedField F := by
  apply (mem_inertiaFixedField_iff F _).mpr
  intro τ hτ
  rw [map_pow]
  rcases ht.inertia_values h hr p hw hz hτ with he | he
  · rw [← he]
  · rw [← he, D.datum.reflection_apply_self, map_neg, neg_sq]

theorem inertia_fixes_of_root {τ : Gal(Ω/F)} (hτ : τ ∈ separableInertia F)
    (hf : τ (Z (D.datum.root i)) = Z (D.datum.root i)) : ∀ x, τ (Z x) = Z x := by
  rcases ht.inertia_values h hr p hw hz hτ with he | he
  · exact fun x => (he x).symm
  obtain ⟨σ, hσ, hn⟩ := ht.moved
  exfalso
  apply hn
  rcases ht.inertia_values h hr p hw hz hσ with hs | hs
  · exact (hs _).symm
  · rw [← hs, he, hf]

end ToralPoint.OnePair

namespace RamifiedRootStage

/-- Simultaneously contain the unramified splitting field and the root, trivialize
an unramified quotient, and descend a point fixed by the inertia kernel of the root. -/
theorem exists_point (P : UnramifiedStage F) (π : UnramifiedQuotient F Γ)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (z : Ω) (hv : ν z = ((1/2 : ℝ) : WithTop ℝ)) (hs : z ^ 2 ∈ inertiaFixedField F)
    (g : Points Ω G) (hg : ∀ τ ∈ separableInertia F, τ z = z → τ • g = g) :
    ∃ Q : RamifiedRootStage F, Q.root = z ∧ P.K ≤ Q.K ∧ Q.K.fixingSubgroup ≤ π.proj.ker ∧
      ∃ w : rationalPoints (baseChanged F Q.K G), towerPoint Ω G w = g := by
  let H := P.K.fixingSubgroup ⊓ π.proj.ker ⊓ MulAction.stabilizer Gal(Ω/F) z ⊓
    MulAction.stabilizer Gal(Ω/F) g
  have ho : IsOpen (H : Set Gal(Ω/F)) :=
    ((P.K.fixingSubgroup_isOpen.inter π.open_ker).inter
      (stabilizer_isOpen_of_isIntegral z)).inter (Facet.OriginFibre.isOpen_point_stabilizer G g)
  let L := IntermediateField.fixedField H
  have he : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup Gal(Ω/F))
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (he ▸ ho)
  have hz : z ∈ L := (IntermediateField.mem_fixedField_iff _ _).mpr fun _ h => h.1.2
  have hP : P.K ≤ L := fun x hx => (IntermediateField.mem_fixedField_iff _ _).mpr fun σ h =>
    (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h.1.1.1 x hx
  have hf : ∀ τ ∈ separableInertia F, τ z = z → τ ∈ L.fixingSubgroup := by
    rw [he]
    intro τ hτ htz
    exact ⟨⟨⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      (mem_inertiaFixedField_iff F _).mp (P.le_inertia hx) τ hτ, π.inertia hτ⟩, htz⟩, hg τ hτ htz⟩
  refine ⟨⟨L, z, hz, hv, hs, hf⟩, rfl, hP, ?_, ?_⟩
  · exact fun σ hσ => (show σ ∈ H from he ▸ hσ).1.1.2
  · exact exists_towerPoint_of_fixed (E := L) fun σ hσ => (show σ ∈ H from he ▸ hσ).2

end RamifiedRootStage

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

namespace LocalLevi.ToralModel

/-- A choice of diagonalizer over the finite stage, including the oriented
exceptional root and the geometric defect formula for the pinned representative. -/
structure RamifiedDiagonalization (A : C.ToralModel) (x : Space C.M)
    (Z : ToralPoint D (SeparableClosure F)) (i : D.I) where
  Q : RamifiedRootStage F
  root_eq : Q.root = Z (D.datum.root i)
  cover : Q.K.fixingSubgroup ≤ π.proj.ker
  split : IsSplitTorus (baseChanged F Q.K C.P.torus.toGrp)
  g : rationalPoints (baseChanged F Q.K C.M)
  diagonal : C.Diagonalizes x Z (towerPoint Ω C.M g)
  z : RegularCartan C.P.toSplitPinning
  a : C.P.toSplitPinning.rootIndex
  coordinates : z.x = C.L.coordinates Z
  exceptional : C.PositiveException z (Z (D.datum.root i)) a
  defect : ∀ σ : Gal(Ω/F), (C.exceptionalFactor a (z.value a) σ)⁻¹ *
    (towerPoint Ω C.M g * (σ • towerPoint Ω C.M g)⁻¹) ∈ modelPoints A.levi

open private LocalLevi.diagonalizer_of_geometric from Langlands.Endoscopy.Weighted.SplitCentralizerTransport

theorem RamifiedDiagonalization.of_geometric {A : C.ToralModel} {x y : Space C.M}
    (R : A.RamifiedDiagonalization x Z i) (hr : ToralRegular Z) (hy : GeometricConjugate x y) :
    ∃ w : rationalPoints (baseChanged F R.Q.K C.M), C.Diagonalizes y Z (towerPoint Ω C.M w) := by
  have := IsGalois.tower_top_of_isGalois F R.Q.K Ω
  exact LocalLevi.diagonalizer_of_geometric R.split R.g R.diagonal hr hy

end LocalLevi.ToralModel

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem ramifiedDiagonalization (h : U.Integral) (A : C.ToralModel)
    (hr : ∀ a ∈ S, ∀ b ∈ S, D.datum.reflectionPerm a b ∈ S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral) (ht : ToralPoint.OnePair F Z S i (1/2)) :
    Nonempty (A.RamifiedDiagonalization (U.y b) Z i) := by
  obtain ⟨g, z, a, hd, he, ha, hi, hc⟩ := U.singleRootDefect h A hz ht
  obtain ⟨P, hs⟩ := A.exists_splitting_stage
  have hZ := (b.integral_iff hz).mp hb
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨Q, hQ, hP, hf, w, rfl⟩ := RamifiedRootStage.exists_point P π _ ht.order
    (ht.inertia_square hZ hr p hw hz) g fun τ hτ hfix =>
      hi τ hτ (ht.inertia_fixes_of_root hZ hr p hw hz hτ hfix)
  exact ⟨⟨Q, hQ, hf, WeilProductRestriction.isSplitTorus_of_le hP hs, w, hd, z, a, he, ha, hc⟩⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
