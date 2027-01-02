import Langlands.Endoscopy.MW.PointNorm
import Langlands.Endoscopy.MW.EndoscopicTwistProof
import Langlands.Endoscopy.MW.SpaceNormProof
import Langlands.Endoscopy.SimultaneousTransfer.NormDet
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Recovering simultaneous transfer norm data in a fixed chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre TwistedTransferFactor CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace SpaceNorm

private theorem inverse_central {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {β : H ≅ H} {g : rationalPoints H}
    (h : β = H.innerIso g) : adjointAt β g⁻¹ = Iso.refl H := by
  apply Iso.ext
  rw [adjointAt, h, Iso.trans_hom, innerIso_inv_hom, Iso.hom_inv_id, Iso.refl_hom]

section Geometric
variable {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : baseChanged F k H ≅ baseChanged F k H}
  (N : NormChart ((baseChange (baseMap F k)).mapIso α) θ) (S : EndoscopicSpace N.P α H)
  {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}
local notation "αk" => Functor.mapIso (baseChange (baseMap F k)) α

private theorem representative (x : S.Points) :
    ∃ (e : Origins N.P αk) (g : SpaceGroup k H), e.val = N.e ∧ x = S.pair g (classOf e) := by
  let e : Origins N.P αk := ⟨N.e, (fibre_iff N.P αk N.e).mpr ⟨N.a, N.pinned⟩⟩
  obtain ⟨g, hg⟩ := (CentralProduct.chart S.origins S.centreMap (classOf e)).surjective x
  exact ⟨e, g, rfl, hg.symm⟩

private theorem fixed_image (hc : Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ)
    (hs : S.IsInduced ξ) {e : Origins N.P αk} (he : e.val = N.e)
    (g : SpaceGroup k H) (β : baseChanged F k H ≅ baseChanged F k H)
    (hz : adjointAt β g⁻¹ = Iso.refl (baseChanged F k H)) (b : SpaceGroup k H) :
    image N S (S.space.chart (S.pair g (classOf e)) b) = classImage (rechart N β g hz) b := by
  let M := rechart N β g hz
  have hi : Independent M S := independent N S hc hs
  obtain ⟨φ, ⟨⟨f, hf, hφ⟩, _, hclass⟩⟩ := identify M S hs hi
  have hef : f = e := Subtype.ext (hf.trans he.symm)
  subst f
  have hb := hφ (b * g)
  change φ (b * g * g⁻¹) = S.pair (b * g) (classOf e) at hb
  rw [mul_inv_cancel_right] at hb
  have hchart : S.space.chart (S.pair g (classOf e)) b = φ b :=
    (hs.2.2.2.1 b g (classOf e)).1.trans hb.symm
  rw [hchart]
  exact hclass b

end Geometric

variable {F : Type u} [Field F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
  (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) θ) (S : EndoscopicSpace N.P α H)
local notation "Ω" => AlgebraicClosure F
local notation "B" => baseChange (toAlgebraicClosure F)

omit [CharZero F] [LocallyOfFiniteType G.X.hom] in
private theorem restrict_image (x : S.Fixed) {β : H ≅ H} (D : NormData α β)
    (h : ∀ b, image N S (S.space.chart x.val b) = classImage D.chart b)
    (T) (hT : S.Restricts T) (δ : rationalPoints H) :
    (∀ a, D.Related δ a ↔ rationalExtend F Ω G a ∈ image N S (T.chart x δ).val) ∧
    (D.Strong δ ↔ ∃ a ∈ image N S (T.chart x δ).val,
      Nonempty (RegularModel ((B).mapIso α) a)) := by
  have he : (T.chart x δ).val = S.space.chart x.val (rationalExtend F Ω H δ) := (hT x δ).1
  rw [he, h, rationalExtend_eq_baseChangeBasePoint]
  refine ⟨fun a => ?_, Iff.rfl⟩
  rw [rationalExtend_eq_baseChangeBasePoint]
  rfl

end SpaceNorm
open SpaceNorm

set_option maxHeartbeats 600000 in
theorem pointNorm : PointNormStatement.{u} := by
  intro F _ _ G H _ _ _ α θ N S ξ hα hw hc hs x
  have : Smooth (baseChanged F (AlgebraicClosure F) H).X.hom := N.Q.isConnectedReductive.smooth
  obtain ⟨hT, β, hβ, _⟩ := endoscopicTwist S hs x
  obtain ⟨e, g, he, hx⟩ := representative N S x.val
  have hg := hβ.1 g (classOf e) hx.symm
  have hz := inverse_central hg
  let M := rechart N ((baseChange (toAlgebraicClosure F)).mapIso β) g hz
  obtain ⟨d, hd, hd'⟩ := normDet G H α β hα M
  let D : NormData α β := ⟨M, hw, d, hd, hd'⟩
  have h (b : SpaceGroup (AlgebraicClosure F) H) :
      image N S (S.space.chart x.val b) = classImage D.chart b := by
    rw [hx]
    exact fixed_image N S hc hs he g _ hz b
  refine ⟨hT, β, D, hβ, ⟨g, hg⟩, ⟨e, g, hz, he, hx, rfl⟩, h, restrict_image N S x D h, ?_⟩
  intro heq σ b
  rw [← h, ← h, heq, hβ.2.2.1]

end Langlands.Endoscopy.MW
