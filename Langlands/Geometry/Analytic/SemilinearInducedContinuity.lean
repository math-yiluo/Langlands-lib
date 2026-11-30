import Langlands.Geometry.Analytic.GroundFieldDisjointUnionProbeCover
import Langlands.Geometry.Analytic.SemilinearAffinoidProbeInverseExtension
import Langlands.Geometry.Analytic.SemilinearInducedPoints

/-! # Affinoid function tests for the semilinear action on an induced space -/

noncomputable section

open CategoryTheory Filter Opposite Set
open scoped Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open SemilinearAffinoidProbe
open PresentedAffinoidAlgebra.InducedAction (correction)

variable {K : CompleteUltrametricField.{u}} {G : Type z} [Group G]
  (H : Subgroup G) (X : K.CompatibleAnalyticCategory.{u, max z v})
  (χ : G →* Aut (op K)) (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)

private theorem copy_intertwines_of_fix (g : G) (c : G ⧸ H) (hg : g • c = c) :
    ((twist H X χ c).hom ≫ copy H X χ c) ≫ actionMap H X χ ρ hχ g =
      (ρ (correction H g c)).asIso.hom ≫ (twist H X χ c).hom ≫ copy H X χ c := by
  rw [Category.assoc, copy_actionMap, actionLeg, hg, Iso.hom_inv_id_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G]

set_option maxHeartbeats 900000 in
private theorem eventually_isNearIdentity_unionPiece (hH : IsOpen (H : Set G))
    (hρ : IsContinuousSemilinearAction ρ)
    {U : SemilinearAffinoidProbe (space.{u, v, z} H X χ)}
    (P : UnionProbePiece.{u, v, z} (twistedCopies H X χ) U)
    (s : U.algebra) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), U.IsNearIdentity ((inducedAction H X χ ρ hχ).ρAut g) s ε := by
  let c := P.label
  let e := (χ c.out⁻¹).asIso.hom.unop
  let : IsIso e := inferInstanceAs (IsIso (χ c.out⁻¹).asIso.hom.unop)
  let V := P.probe.inverseScalarExtensionProbe e
  let b := P.probe.inverseScalarExtensionProbeIso e
  let i : U.topPresentation.overField ≅ V.topPresentation.overField := P.comparison ≪≫ b.symm
  let j := (twist H X χ c).hom ≫ copy H X χ c
  have hb : b.hom ≫ P.probe.arrow ≫ (twist H X χ c).inv = V.arrow :=
    P.probe.inverseScalarExtensionProbe_comm e
  have hb' : b.inv ≫ V.arrow ≫ (twist H X χ c).hom = P.probe.arrow := by
    simp only [← hb, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hi : i.hom ≫ V.arrow ≫ j = U.arrow := by
    change (P.comparison.hom ≫ b.inv) ≫ V.arrow ≫
      (twist H X χ c).hom ≫ copy H X χ c = _
    rw [Category.assoc, reassoc_of% hb']
    exact P.comparison_comm
  let t := V.topPresentation.fieldChangingPullback U.topPresentation i.inv s
  have hn := eventually_cosetCorrection H hH c (hρ V t ε hε)
  filter_upwards [hn] with g hg
  apply U.isNearIdentity_of_intertwiningIso V i j hi _ (ρ (correction H g c)) _ s hg.2
  exact copy_intertwines_of_fix H X χ ρ hχ g c hg.1

/-- The semilinear action induced from an open subgroup satisfies every
affinoid domain and function test whenever the original action does. -/
theorem isContinuousSemilinearAction_inducedAction (hH : IsOpen (H : Set G))
    (hρ : IsContinuousSemilinearAction ρ) :
    IsContinuousSemilinearAction (inducedAction H X χ ρ hχ).ρAut := by
  intro U s ε hε
  let C := fixedFieldUnionProbeCover.{u, v, z} (twistedCopies H X χ) U
  exact C.cover.eventually_isNearIdentity (inducedAction H X χ ρ hχ).ρAut s ε
    (fun i => eventually_isNearIdentity_unionPiece H X χ ρ hχ hH hρ (C.piece i)
      (C.cover.sectionRestriction i s) ε hε)

end Langlands.Analytic.SpaceOverField.SemilinearInduction
