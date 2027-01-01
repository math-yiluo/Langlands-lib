import Langlands.Endoscopy.Weighted.OrdinaryDiscModel
import Langlands.Endoscopy.Nonstandard.LaurentExtensionProof
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.Endoscopy.TwistedTransferProof
import Langlands.Ngo.CameralEndoscopy

/-! # Simultaneous local models and transfer on the disc -/

noncomputable section
namespace Langlands.Ngo.PointedDatum

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.Weighted LocalModel
open Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
open Langlands.LocalGalois.Separable Langlands.Ngo.Nonstandard ToralTwist
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {D : BasedDatum.{0,0,0}} {ρG : Γ →* basedAutomorphisms D.datum D.base}
  {d : PointedDatum D ρG}

section Models
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
  (k : Type) [Field k] [Algebra k ↥𝒪[F]] (R : DiscReduction d π)

/-- The reductive groups and twisted Cartan quotients all use the same
reduction to the endoscopic component group. -/
structure DiscComparison where
  G : DiscFrame.FramedLevi k R.ambient
  H : DiscFrame.FramedLevi k R.endoscopic
  A : ToralTwist (Spec.algebraMap k ↥𝒪[F]) R.outer (basedAutomorphisms D.datum D.base).subtype
  B : ToralTwist (Spec.algebraMap k ↥𝒪[F]) R.associated.Q
    (basedAutomorphisms d.H.datum d.H.base).subtype
  W : A.Weyl
  V : B.Weyl
  ν : B.base.bundle ⟶ A.base.bundle
  transfer : R.datum.IsTransfer R.associated A B ν

namespace DiscComparison

theorem nonempty {p : ℕ} [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup) :
    Nonempty (DiscComparison k R) := by
  obtain ⟨G⟩ := R.ambient.framedLevi k hw
  obtain ⟨H⟩ := R.endoscopic.framedLevi k (p := p) (fun h => hw (h.trans d.endoscopic_weyl_dvd))
  obtain ⟨A⟩ := ToralTwist.exists_of_descent (Spec.algebraMap k ↥𝒪[F]) R.outer
    (basedAutomorphisms D.datum D.base).subtype affineTwist twistMap
  obtain ⟨B⟩ := ToralTwist.exists_of_descent (Spec.algebraMap k ↥𝒪[F]) R.associated.Q
    (basedAutomorphisms d.H.datum d.H.base).subtype affineTwist twistMap
  obtain ⟨W⟩ := toralTwistWeyl _ _ _ A
  obtain ⟨V⟩ := toralTwistWeyl _ _ _ B
  obtain ⟨ν, ht, -⟩ := (twistedTransfer R.datum R.associated A B).1
  exact ⟨G, H, A, B, W, V, ν, ht⟩

variable {k R} (M : DiscComparison k R)

theorem families {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H) :
    ∃ (U : LocalLieFamily M.G.C e) (Z : LocalLieFamily M.H.C (es ())),
      (d.unweightedData (es := es) U Z).Good :=
  d.exists_prescribed_data π e es M.G.C M.H.C M.G.levi M.G.integral M.H.levi M.H.integral

/-- The two quotient maps send the same Cartan point to matching parameters
when both charts are taken in a common frame. -/
theorem cover {T : Over (Spec (CommRingCat.of ↥𝒪[F]))} (s : R.P.F.obj (op T))
    (x : T ⟶ (Over.pullback (Spec.algebraMap k ↥𝒪[F])).obj (toralSpace k D.X)) :
    (M.B.space.chart (R.associated.overH.map.app _ s) x ≫ M.B.cover) ≫ M.ν =
      M.A.space.chart (R.datum.overG.map.app _ s) x ≫ M.A.cover := by
  have h := TorsorDatum.IsTransfer.framed (d := R.datum) (E := R.associated)
    (A := M.A) (B := M.B) M.transfer
  erw [M.B.cover_chart, M.A.cover_chart, h.1, Category.assoc, ← Functor.map_comp,
    Cameral.cover_transfer]

end DiscComparison
end Models

namespace DiscComparison
attribute [local instance] LocalField.Laurent.valuativeRel laurentAlgebra laurentSepAlgebra
open LaurentExtension
variable {k : Type} [Field k] [Finite k]
  {π : UnramifiedQuotient (LaurentSeries k) Γ} {R : DiscReduction d π}
  (M : DiscComparison k R)
local notation "K" => SeparableClosure (LaurentSeries k)

/-- An integral common representative controls both generic regularity loci
and gives an integral extension on the endoscopic base. -/
theorem extend (b : IntegralRegularParameter π d.parameterAction d.rootSet)
    (X : ToralPoint D K) (hx : toralOrbit d.rootSet X = b.val.val)
    (c : Over.mk (laurentPoint k) ⟶ M.B.base.bundle)
    (hc : M.B.space.chart R.endoscopic.q (toralPointMorphism X) ≫ M.B.cover =
      geometricProjection (laurentPoint k) K ≫ c) :
    M.A.space.chart R.ambient.q (toralPointMorphism X) ≫ M.A.cover =
      geometricProjection (laurentPoint k) K ≫ c ≫ M.ν ∧
    (c ≫ M.ν).left ⁻¹ᵁ M.A.regular = ⊤ ∧ c.left ⁻¹ᵁ M.B.regular = ⊤ ∧
    ∃ s : Over.mk (𝟙 (Spec (CommRingCat.of ↥𝒪[LaurentSeries k]))) ⟶ M.B.base.bundle,
      c.left = laurentPoint k ≫ s.left := by
  have ht : M.A.space.chart R.ambient.q (toralPointMorphism X) ≫ M.A.cover =
      geometricProjection (laurentPoint k) K ≫ c ≫ M.ν := by
    exact (M.cover R.frame.q (toralPointMorphism X)).symm.trans
      ((congrArg (· ≫ M.ν) hc).trans (Category.assoc _ _ _))
  have hr := toralRegular_of_toralOrbit b.val hx
  refine ⟨ht, regular R.ambient.q M.A X hr _ ht,
    regular R.endoscopic.q M.B (D := d.H) X (fun i => hr i.val) _ hc, ?_⟩
  have hX := (RegularParameter.integral_iff b.val hx).mp b.property
  obtain ⟨s, hs⟩ := extendFrame (LaurentSeries k) R.associated.Q R.endoscopic.q
  obtain ⟨z, hz⟩ := extendPoint X fun x => (mem_sepClosureIntegers_iff_addValuation _).mpr (hX x)
  have : IsAffineHom M.B.base.bundle.hom := M.B.affineBase
  apply descend (LaurentSeries k) c (M.B.space.chart s z ≫ M.B.cover)
  rw [← Category.assoc, ← M.B.space.naturality, hs, hz]
  exact hc.symm

end DiscComparison
end Langlands.Ngo.PointedDatum
