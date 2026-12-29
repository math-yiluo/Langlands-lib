import Langlands.Ngo.Hitchin.PointedCameralFactors
import Langlands.Ngo.Hitchin.PointedComponentBaseChangeProof
import Langlands.Ngo.Hitchin.ParameterBaseChangeProof
import Langlands.Ngo.Hitchin.TameComponentDiscsProof
import Langlands.Ngo.Hitchin.CameralPicardSupportProof
import Langlands.Ngo.Hitchin.LineFrameDegreeProof

/-! # Computing the defect from local kernel dimensions on the pointed space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

private theorem localDimensions {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {I : Type u} [Fintype I]
    (Q : I → GroupScheme (Spec (.of Ω))) (n : I → ℕ)
    (ha : ∀ i, IsAffineHom (Q i).X.hom) (hs : ∀ i, Smooth (Q i).X.hom)
    (hd : ∀ i, topologicalKrullDim (Q i).X.left = (n i : WithBot ℕ∞)) :
    (∑ i, topologicalKrullDim (Q i).X.left) = ((∑ i, n i : ℕ) : WithBot ℕ∞) ∧
    topologicalKrullDim (GroupScheme.pi Q).X.left = ((∑ i, n i : ℕ) : WithBot ℕ∞) := by
  refine ⟨?_, PicardDisc.product_dimension Q ha hs n hd⟩
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hd i

theorem pointedCameralFactors : PointedCameralFactorsStatement.{u,v,w} := by
  intro k _ X _ _ _ I _ M N _ _ _ _ _ _ R _ β hk Θ _ _ τ α B δ E W
    P _ _ _ s hs Jc σ h D e he hr J₀
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro π rs F σ₀ hπ hsm haf S e₀ B' Y _ f q hY a U Δ S' a' rs' π' σ' l hl
    x hπ' r R' L hmono Ω _ _ z b p t Xz y r₀ pair m
  let i := (Over.mapPullbackAdj f).counit.app S
  have hc : ComparesParameters a a' (pullback.fst (E.twistedBase D).hom q) i.left
      (changedFamilyMap hY i) := by
    dsimp only [a']
    rw [evaluation_changeRepresentation]
    exact changedParameter_compares hY i a
  let z₀ : Over.mk t ⟶ U := Over.homMk b rfl
  obtain ⟨⟨A⟩, ht⟩ := pointedComponentBaseChange π rs a a' hc σ₀ hπ F l hl x hmono z z₀ rfl
  have hreg := FramedFibre.regularOpen_special_nonempty rs a b
  obtain ⟨Fr⟩ := AdaptedFrames.nonempty_of_curve X t rs p D hreg
  refine ⟨A, Fr, ?_⟩
  intro ev hev
  have comp := tameComponentDiscs.{u,v,w,u} k X β hk B E W P s hs e he h D Ω t p hr hreg Fr
  obtain ⟨_, G, hafG, hsmG, E', hE⟩ := comp.2 y r₀ pair A ht
  refine ⟨G, hafG, hsmG, E', ?_⟩
  intro I' _ _ b' C C' j
  let := (Spec.preimage t).hom.toAlgebra
  intro Z
  have hd := (hE I' b').2.2.2.2.2.2.2.1
  refine ⟨hd, ?_⟩
  obtain ⟨T, ξ, hfin, d, c, Q, hT, hpos, hcoords, hlocal, hlie, hsub, _, hdeg, hp⟩ :=
    cameralPicardSupport k X β hk B E W P s F hs (W.deckSections_frame s hs)
      (W.deckSections_coord s hs) D S a σ₀ hπ (fun _ => W.twistedAction_chart E D) Ω b j hd
  have ha (u : T) : IsAffineHom (Q u).X.hom := (hlocal u).2.1.2.2.2.2.2.1
  have hsQ (u : T) : Smooth (Q u).X.hom := (hlocal u).2.1.2.2.2.2.2.2.1
  have hdim := localDimensions Q (fun u => Local.lieDefectDimension (ξ u)) ha hsQ
    (fun u => (hlocal u).2.2)
  have hsum : m = ∑ u : T, Local.lieDefectDimension (ξ u) := by
    rw [← Finset.sum_coe_sort] at hlie
    exact hlie
  rw [← hsum] at hdim
  refine ⟨T, ξ, hfin, d, c, Q, hT, hpos, ?_, hlocal, hdim.1, hdim.2, hlie, hsub,
    hdeg lineFrameDegree, hp⟩
  intro u
  obtain ⟨hu, hframe, hsq, hdisc, hcond⟩ := hcoords u
  exact ⟨⟨d u, hu, hframe⟩, hu, hsq, hdisc, hcond⟩

end Langlands.Ngo.Hitchin
