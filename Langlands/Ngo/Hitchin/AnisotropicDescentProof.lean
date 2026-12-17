import Langlands.Ngo.Hitchin.AnisotropicDescent
import Langlands.Ngo.Hitchin.AnisotropicOpenProof
import Langlands.Ngo.Hitchin.NeutralStalkTransportProof
import Langlands.Ngo.Hitchin.ParameterBaseChangeProof
import Langlands.Ngo.Hitchin.PointedCentralizerComparisonProof

/-!
# Descent of the anisotropic open along an integral surjection

The neutral component comparison on each pointed space is transported
along the cartesian comparison with the original regular family.
-/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.EtaleFamilyComponents (Geometric)
open Langlands.AlgebraicGeometry.EtaleRelationQuotient (germ)
open Langlands.AlgebraicGeometry.EtaleRelationQuotient renaming projection → quotientProjection
open Langlands.Topology (FrontierStratification)

universe u v w d e

namespace Langlands.Ngo.Hitchin

/-- At a geometric point the neutral cocharacter map and the germ of the
lattice projection have the same kernel. -/
private theorem neutralStalkOfDualImage {B : Scheme.{u}} (Y : Over B)
    (S : FrontierStratification Y.left) {G : Type d} [Group G] [Finite G]
    {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (ρ : Representation ℤ G N) {K : Type e} [Field K] [IsAlgClosed K] [CharZero K]
    (W₀ : (Multiplicative N →* Kˣ) → Subgroup G)
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    {C : Geometric Y.left → AddCommGrpCat.{u+1}} (q : GeometricComponentMaps C N)
    (hq : HasDualImage (A := Y) (F ∘ S.label) q (fun Q =>
      (Local.fixedDualPoints (ρ.comp Q.2.subtype) K : Set (Multiplicative N →* Kˣ))))
    (t : Geometric Y.left) :
    Nonempty ((↑((Scheme.pointSmallEtale t.s).sheafFiber.obj
      (neutralComponentSheaf ρ (F ∘ S.label)) : AddCommGrpCat.{u}) : Type u) ≃ C t) := by
  let p := F ∘ S.label
  let Q := p (t.s (IsLocalRing.closedPoint t.K))
  obtain ⟨hsurj, him⟩ := hq t
  obtain ⟨hann, hrel⟩ := cocharacterRelations.{d, u, e, u+1} N K
  have hqker : neutralRelations ρ Q = (q t).ker := by
    obtain ⟨hfixed, _⟩ := (hrel G ρ W₀).2.2.2.2 Q
    rw [hfixed, ← hann _ (q t)]
    exact congrArg cocharacterAnnihilator him.symm
  have hp := (componentSheaves Y.left S G N ρ K W₀ F hF).1.2.2.1
  let U := Scheme.Etale.mk (𝟙 Y.left)
  let z : (Scheme.pointSmallEtale t.s).fiber.obj U := Over.homMk t.s (Category.comp_id t.s)
  obtain ⟨hgsurj, hgker⟩ := hp t.K t.s U z
  let g := (germ (quotientProjection (neutralRelations ρ ∘ p)) t.s U z).hom
  let eg := QuotientAddGroup.quotientKerEquivOfSurjective g hgsurj
  let eKer := QuotientAddGroup.quotientAddEquivOfEq (hgker.trans hqker)
  let eq := QuotientAddGroup.quotientKerEquivOfSurjective (q t) hsurj
  exact ⟨(eg.symm.trans (eKer.trans eq)).toEquiv⟩

/-- The original regular base has a unique anisotropic open whose pullback
at every geometric mark selects exactly the invariant-free strata. -/
theorem anisotropicDescent : AnisotropicDescentStatement.{u, v, w, d, e} := by
  intro B₀ X₀ _ A₀ C₀ rs₀ a₀ J₀ J₀' D c₀ hneutral k _ _ b hb hs X _ _ q h A _ f hf
    C p rs a T π _ _ P _ J J' _ _ _ _ _ eJ I M _ N _ _ _ R G _ _ ρ K _ _ _ W₀
    Mark S F hF hmodels
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨hcmp, _, r, ⟨hr, hprop⟩, _⟩ := parameterBaseChange B₀ _ X₀ X b q h C₀ A₀ A f a₀ rs₀
  obtain ⟨hrint, hrsurj⟩ := hprop hf hb hs
  have hstalk (x : Mark) : NeutralStalkComparison X₀ J₀' c₀
      (forgetToRegular X rs a π (fixedMark X x A) ≫ r) ρ (F x ∘ (S x).label) := by
    obtain ⟨u, ⟨_, hcart, hiso⟩, _⟩ := pointedCentralizerComparison B₀ _ X₀ X A₀ A C₀ T C
      a₀ a p f.left (changedFamilyMap h f) hcmp rs₀ rs r hr.w π x
    obtain ⟨e'⟩ := hiso J₀' J' eJ
    obtain ⟨_, _, _, model, hdual, _⟩ := hmodels x
    intro L _ _ z
    obtain ⟨ec⟩ := (neutralStalkTransport.{u, d} B₀ _ X₀ D C₀ J₀' c₀ X _ C J'
      (pointedParameter X rs a π x) _ u hcart.cartesian e').1 L z
    obtain ⟨es⟩ := neutralStalkOfDualImage (pointedSpace X rs a π x) (S x) ρ W₀ (F x)
      (hF x) model.q hdual ⟨L, z⟩
    exact ⟨es.trans ec⟩
  obtain ⟨hU, hres⟩ := anisotropicOpen B₀ X₀ A₀ C₀ rs₀ a₀ J₀ J₀' hneutral k X A T C π rs a
    r G N ρ S F hF hstalk
  exact ⟨hU, r, hr, hrint, hrsurj, hres⟩

end Langlands.Ngo.Hitchin
