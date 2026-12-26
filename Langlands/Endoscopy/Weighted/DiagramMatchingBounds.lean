import Langlands.Endoscopy.Weighted.PinnedMatchingLocus
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Absolute.SolvableComplementOfQuotient
import Langlands.GroupScheme.Torus.ResidueRankComparison

/-! # Numerical bounds for the matching diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (D : DiagramReference F)

local notation "Ω" => SeparableClosure F
local notation "K₀" => AlgebraicClosure F
local notation "𝕊" => Spec (CommRingCat.of (SeparableClosure F))
local notation "𝕂" => Spec (CommRingCat.of (AlgebraicClosure F))

namespace DiagramReference

/-- The dimension term in the endoscopic prime bound. -/
def DimensionBound : Prop :=
  letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  ∃ e : ℕ, 0 < e ∧ FML.ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ) ∧
    Module.finrank F (Additive (lieKernel D.H F)) * e + 1 < residueChar F

private def overClosure {G : GroupScheme (Spec (CommRingCat.of F))} {I : Type} [Finite I]
    (e : baseChanged F Ω G ≅ splitTorus 𝕊 I) :
    (GroupScheme.baseChange (toAlgebraicClosure F)).obj G ≅ splitTorus 𝕂 I := by
  let b := baseMap F Ω
  let c := baseMap Ω K₀
  have he : c ≫ b = toAlgebraicClosure F := by
    unfold c b baseMap toAlgebraicClosure
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F Ω]
  exact eqToIso (congrArg (fun k => (GroupScheme.baseChange k).obj G) he.symm) ≪≫
    baseChangeCompIso b c G ≪≫ (GroupScheme.baseChange c).mapIso e ≪≫ splitTorus.baseChangeIso c I

private theorem rank_le {I J : Type} [Finite I] [Finite J]
    (e : baseChanged F Ω D.T.toGrp ≅ splitTorus 𝕊 I)
    (d : baseChanged F Ω D.U.toGrp ≅ splitTorus 𝕊 J) : Nat.card J ≤ Nat.card I := by
  have hs : Function.Surjective (rationalPoints.map D.ξ) := by
    intro y
    obtain ⟨x, hx⟩ := D.quotient.1 (baseChangeCoeffEquiv F Ω D.U.toGrp y)
    exact ⟨(baseChangeCoeffEquiv F Ω D.T.toGrp).symm x,
      (baseChangeCoeffEquiv F Ω D.U.toGrp).injective hx⟩
  apply splitTorus.card_le_of_rationalPoints_surjective (e.inv ≫ D.ξ ≫ d.hom)
  intro y
  obtain ⟨x, hx⟩ := hs (y ≫ d.inv.hom.hom)
  refine ⟨x ≫ e.hom.hom.hom, ?_⟩
  rw [rationalPoints.map_apply] at hx ⊢
  have h : e.hom.hom.hom ≫ (e.inv ≫ D.ξ ≫ d.hom).hom.hom = D.ξ.hom.hom ≫ d.hom.hom.hom := by
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id_assoc, Grp.comp_hom_hom]
  rw [Category.assoc, h, ← Category.assoc, hx, Category.assoc, ← Grp.comp_hom_hom,
    Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

/-- Each closed geometric split subtorus of the endoscopic group has
rank at most that of the geometric reference torus in the Levi. -/
theorem rank_comparison {I : Type} [Finite I]
    (i : splitTorus 𝕂 I ⟶ (GroupScheme.baseChange (toAlgebraicClosure F)).obj D.H)
    (hi : IsClosedSubgroup i) :
    ∃ (J : Type) (_ : Finite J), Nat.card I ≤ Nat.card J ∧
      Nonempty ((GroupScheme.baseChange (toAlgebraicClosure F)).obj D.T.toGrp ≅ splitTorus 𝕂 J) := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have := D.redG.isAffineHom
  have := D.redG.smooth
  have := D.redH.isAffineHom
  have := D.redH.smooth
  have ht := (maximalTorusBaseChange F Ω _ _ D.t D.maxT.1 D.maxT.2.1).mp D.maxT
  have hu := (maximalTorusBaseChange F Ω _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  obtain ⟨J, _, ⟨e⟩⟩ := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨J', _, ⟨d⟩⟩ := hu.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hH := D.redH.baseChange_toAlgebraicClosure
  have := hH.smooth
  have := hH.isAffineHom
  have := hH.connectedSpace
  have hu' := (maximalTorusBaseChange F K₀ _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  refine ⟨J, inferInstance, le_trans ?_ (D.rank_le e d), ⟨overClosure e⟩⟩
  exact card_le_card_of_isMaximalTorus _ (A := splitTorus.commGroupScheme 𝕂 I) hu' hi J' I
    (overClosure d) (Iso.refl _)

section
local instance : IsAffineHom D.G.X.hom := D.redG.isAffineHom

/-- Surjectivity of the reference quotient controls the totient term. -/
theorem endoscopic_bound (h : WaldspurgerGroupBound F D.G) (hd : D.DimensionBound) :
    letI : IsAffineHom D.H.X.hom := D.redH.isAffineHom
    WaldspurgerGroupBound F D.H := by
  intro I _ i hi
  obtain ⟨J, hJ, hle, ⟨e⟩⟩ := D.rank_comparison i hi
  have hc := (D.maxT.2.1.baseChange (toAlgebraicClosure F)).iso_comp e.symm
  obtain ⟨a, ha, hva, -, hma⟩ := h J _ hc
  obtain ⟨b, hb, hvb, hdb⟩ := hd
  have hab : a = b := by exact_mod_cast (WithTop.coe_injective (hva.symm.trans hvb))
  subst b
  exact ⟨a, ha, hva, hdb, fun m hm hmr => hma m hm (hmr.trans hle)⟩

local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

theorem endoscopic_bound_iff (h : WaldspurgerGroupBound F D.G) :
    WaldspurgerGroupBound F D.H ↔ D.DimensionBound := by
  refine ⟨fun hb => ?_, D.endoscopic_bound h⟩
  have := D.redH.smooth
  have hu := (maximalTorusBaseChange F K₀ _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  obtain ⟨I, _, ⟨e⟩⟩ := hu.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨a, ha, hv, hd, -⟩ := hb I _ (hu.2.1.iso_comp e.symm)
  exact ⟨a, ha, hv, hd⟩

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type*} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} (T : TwistedLeviModel A U m)

include T in
theorem levi_bound : WaldspurgerGroupBound F D.G := by
  have := T.isConnectedReductive_ambient.smooth
  exact T.bound.of_closedSubgroup T.isClosedSubgroup_hom

include T in
/-- A Lie dimension comparison suffices to use both numerical bounds
with just the original ambient prime hypothesis. -/
theorem bounds_of_dimension_le
    (hd : Module.finrank F (Additive (lieKernel D.H F)) ≤
      Module.finrank F (Additive (lieKernel G F))) :
    WaldspurgerGroupBound F D.G ∧ WaldspurgerGroupBound F D.H := by
  have hg := D.levi_bound T
  refine ⟨hg, D.endoscopic_bound hg ?_⟩
  have := D.redG.smooth
  have ht := (maximalTorusBaseChange F K₀ _ _ D.t D.maxT.1 D.maxT.2.1).mp D.maxT
  obtain ⟨I, _, ⟨e⟩⟩ := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hc := (ht.2.1.iso_comp e.symm).comp (T.isClosedSubgroup_hom.baseChange (toAlgebraicClosure F))
  obtain ⟨a, ha, hv, hdim, -⟩ := T.bound I _ hc
  exact ⟨a, ha, hv, lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right a hd) 1) hdim⟩

end
end DiagramReference
end Langlands.Endoscopy.Weighted
