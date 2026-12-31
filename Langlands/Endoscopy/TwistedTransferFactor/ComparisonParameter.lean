import Langlands.Endoscopy.TwistedTransferFactor.DualRestriction
import Langlands.Endoscopy.TwistedTransferFactor.Lambda

/-! # The kernel parameter of the comparison cocycle -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor ZPair
open Intermediary CentralPairing
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

namespace DualSection

variable {W Y : Type u} [Group W] [TopologicalSpace W] [AddCommGroup Y]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {J : MatrixLGroup W} {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D K z J} {f : ZPair.Hom d} {i : Points Y →* D.group}
  {α : W →* MulAut (Points Y)} {B : Type u} [CommGroup B] [TopologicalSpace B]
  [MulDistribMulAction W B] (S : DualSection α (target J) (f.ξ.comp i) B)

/-- Difference from the splitting of the auxiliary L-group. -/
def component (w : W) : (target J).ker :=
  ⟨S.g w * (d.s w)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, S.section_over, d.s_over, mul_inv_cancel]⟩

/-- Its projection to the dual kernel torus. -/
def sectionParameter : W → Points (Central K z) := project d ∘ S.component

end DualSection

/-- The restriction of the comparison, the criterion for literal inversion, and the
character when the contribution of the auxiliary section is a coboundary. -/
def ComparisonParameterStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {J : MatrixLGroup W} {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
    {d : DualRealization D K z J} (f : ZPair.Hom d), IsClosed (J.dual : Set (ComplexGL J.n)) →
    ∀ {Y : Type u} [AddCommGroup Y] (i : Points Y →* D.group) (α : W →* MulAut (Points Y)),
    Realizable (source D) i α →
    ∀ {B C : Type u} [CommGroup B] [TopologicalSpace B] [CommGroup C] [TopologicalSpace C]
      [MulDistribMulAction W B] [MulDistribMulAction W C]
      (S : DualSection α (target J) (f.ξ.comp i) B)
      (V : DualSection α (target L.toMatrixLGroup) ((Subgroup.inclusion D.le).comp i) C),
      let U := subgroup (source D) i α
      let p := proj (source D) i α
      ∀ ρ, S.Restricts V ρ → ∀ r s b, S.R.LiftRatio p S.g (f.ξ.comp U.subtype) r →
        V.R.LiftRatio p V.g ((Subgroup.inclusion D.le).comp U.subtype) s →
        (S.pullback V).IsParameter p r s b →
        ρ ∘ b = S.sectionParameter * f.parameter⁻¹ ∧
        (ρ ∘ b = f.parameter⁻¹ ↔ ∀ w, (S.component w).val ∈ d.i.range) ∧
        ∀ (σ : W →* (K ≃ₐ[F] K)), RespectsGalois d σ →
        ∀ (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
        Toral.IsTorusCorrespondence F K σ art P →
        let hZ := z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
        (∃ t, S.sectionParameter = boundary σ hZ t) →
        ∀ n, Corresponds σ P n hZ (ρ ∘ b) (f.lambdaH P n)⁻¹ ∧
          Corresponds σ P n hZ (ρ ∘ b⁻¹) (f.lambdaH P n)

end Langlands.Endoscopy.TwistedTransferFactor
