import Langlands.Endoscopy.TwistedTransferFactor.AuxiliaryComparison
import Langlands.Endoscopy.TwistedTransferFactor.ZParameter

/-! # Restriction from the dual pullback to the dual kernel torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor ZPair
universe u
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace DualSection

variable {W Y : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {J : MatrixLGroup W} {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D K z J} {f : ZPair.Hom d} {i : Points Y →* D.group}
  {α : W →* MulAut (Points Y)} {B C : Type u} [CommGroup B] [TopologicalSpace B]
  [CommGroup C] [TopologicalSpace C] [MulDistribMulAction W B] [MulDistribMulAction W C]
  (S : DualSection α (target J) (f.ξ.comp i) B)
  (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C)

/-- The projection to the dual of the central kernel on the auxiliary torus. -/
def onKernel : B →* Points (Central K z) :=
  (project d).comp (S.R.k.codRestrict (target J).ker S.R.kernel)

/-- Restriction to the central kernel on the model of the dual pullback. -/
def Restricts (ρ : (S.pullback V).quotient.Q →* Points (Central K z)) : Prop :=
  ∀ x y, ρ ((S.pullback V).quotient.proj (x, y)) = S.onKernel x

end DualSection

/-- Exactness, quotient topology and Weil action for restriction to the kernel torus. -/
def DualRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {J : MatrixLGroup W} {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
    {d : DualRealization D K z J} (f : ZPair.Hom d), IsClosed (J.dual : Set (ComplexGL J.n)) →
    ∀ (σ : W →* (K ≃ₐ[F] K)), RespectsGalois d σ →
    ∀ {Y : Type u} [AddCommGroup Y] (i : Points Y →* D.group) (α : W →* MulAut (Points Y)),
    (∀ t, source D (i t) = 1) →
    (∀ x, source D x = 1 → (∀ t, x * i t = i t * x) → x ∈ i.range) →
    ∀ {B C : Type u} [CommGroup B] [TopologicalSpace B] [CommGroup C] [TopologicalSpace C]
      [MulDistribMulAction W B] [MulDistribMulAction W C]
      (S : DualSection α (target J) (f.ξ.comp i) B)
      (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C),
      let P := S.pullback V
      (∃! ρ, S.Restricts V ρ) ∧ ∀ ρ, S.Restricts V ρ →
        IsQuotientMap ρ ∧
        (∀ w x, ρ (P.quotient.action w x) = dualAct σ (centralAction K z) w (ρ x)) ∧
        Function.Injective (fun y : C => P.quotient.proj (1,y)) ∧
        ∀ x, ρ x = 1 ↔ ∃ y, x = P.quotient.proj (1,y)

end Langlands.Endoscopy.TwistedTransferFactor
