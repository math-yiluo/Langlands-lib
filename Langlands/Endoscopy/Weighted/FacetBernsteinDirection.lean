import Langlands.Endoscopy.Weighted.FacetBernsteinHeight
import Langlands.Endoscopy.Weighted.FacetIwahoriMinimal

/-! # A generic cocharacter pointing into the adapted alcove -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {H : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.toGrp.X.hom]
  {a : H.toGrp ⟶ Y.C.G}

omit [FiniteDimensional ℝ V] in
/-- The relative root evaluations of `c₀ - v₀` can be scaled by one positive integer
to those of a generic split cocharacter. Its dynamic parabolic is contained in `J.Q`.
The rational direction `d` records the full pairing on the absolute character lattice. -/
theorem exists_bernstein_direction (J : Y.Parabolic T q) (h₀ : t.Position v₀)
    (hc : t.Adapted v₀ c₀ q) (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = Y.C.point b) :
    ∃ (ν : cocharacterLattice H) (d : ToralPoint D ℚ),
      t.RationalDirection d ∧
      (∀ b : R, 0 < (c₀ - v₀) (D.datum.root b) → 0 < d (D.datum.root b)) ∧
      (∀ χ, d χ = (latticePairing H (Y.C.restrict ha hs χ) ν : ℚ)) ∧
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ a) = torusCentralizer a ∧
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ a) ≤ SubgroupFunctor.range J.Q.p := by
  obtain ⟨l, hl, hroot⟩ := Y.realizes.exists_direction_sub hc.1.1 h₀
  obtain ⟨n, hn, ν, hν⟩ := Y.realizes.exists_multiple_restrict ha hs hl
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  let d : ToralPoint D ℚ := (n : ℚ) • l
  have he (χ : D.X) : d χ = (latticePairing H (Y.C.restrict ha hs χ) ν : ℚ) := (hν χ).symm
  have hd (b : R) : d (D.datum.root b) = n * (c₀ - v₀) (D.datum.root b) := by
    change (n : ℚ) * l (D.datum.root b) = _
    rw [hroot b]
  have hgen : IsGenericCocharacter a ν := by
    intro α hα hz
    obtain ⟨hne, b, hb, rfl⟩ := (Y.C.mem_relativeRoots_iff ha hs α).mp hα
    have h0 : (c₀ - v₀) (D.datum.root b) = 0 := by
      apply (mul_eq_zero.mp (show (n : ℚ) * (c₀ - v₀) (D.datum.root b) = 0 from ?_)).resolve_left hn'.ne'
      rw [← hd ⟨b, hb⟩, he, hz, Int.cast_zero]
    exact hne ((Y.realizes.mem_minimalRoots_iff ha hs b).mp (hc.2.2.1 ⟨b, hb⟩ h0)).2
  have : ConnectedSpace Y.C.G.X.left := Y.C.redG.connectedSpace
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : Smooth Y.C.G.X.hom := Y.C.redG.smooth
  refine ⟨ν, d, ?_, fun b hb => (hd b).symm ▸ mul_pos hn' hb, he,
    ha.1.1.dynamicCentralizer_eq_torusCentralizer a ν hgen, ?_⟩
  · intro τ χ
    change (n : ℚ) * l (t.weight τ χ) = n * l χ
    rw [hl]
  · obtain ⟨ψ, hψ, hp, -⟩ := J.restricts.exists_cocharacter J.Q
    rw [hp.2, (Y.C.inApartment_restrict ha hs ν).parabolic_le_iff hψ]
    intro b hb hw
    have hnonneg : 0 ≤ (c₀ - v₀) (D.datum.root b) := by
      apply nonneg_of_mul_nonneg_right _ hn'
      rw [← hd ⟨b, hb⟩, he]
      exact_mod_cast hw
    rcases hnonneg.eq_or_lt with hzero | hpos
    · exact le_of_eq ((J.pairing_eq_zero_iff hb).mpr
        (J.minimalRoots_subset (hc.2.2.1 ⟨b, hb⟩ hzero.symm))).symm
    · exact (J.mem_roots_iff ⟨b, hb⟩).mp (hc.2.2.2 ⟨b, hb⟩ hpos)

end Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic
