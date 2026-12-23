import Langlands.Endoscopy.Classical.EvenOrthogonalRationalComparison

/-! # Uniqueness of the maximal standard type and separation of the split orthogonal wings -/

noncomputable section
set_option maxHeartbeats 1400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic
universe u v

namespace CoTempered.RationalRealization
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)
local notation "S" => Spec (CommRingCat.of F)

private theorem dynamic_le {χ ψ : (Gm S).toGrp ⟶ D.chart.G}
    (h : (Dynamic.parabolic χ).rationalPoints ≤ (Dynamic.parabolic ψ).rationalPoints) :
    Dynamic.parabolic χ ≤ Dynamic.parabolic ψ := by
  obtain ⟨A, _, _, a, _, _, ha, _, _, _, he, _, _⟩ := exists_dynamicParabolicDatum D.chart.reductive χ
  obtain ⟨B, _, _, b, _, _, hb, _, _, _, hf, _, _⟩ := exists_dynamicParabolicDatum D.chart.reductive ψ
  have := ha.isClosedSubgroup.isAffineHom
  have := ha.smooth
  have := D.chart.reductive.smooth
  have := D.chart.reductive.connectedSpace
  have := ha.connectedSpace
  rw [← he, ← hf]
  apply SubgroupFunctor.range_le_of_localField_points hb.isClosedSubgroup
  rw [he, hf]
  exact h

/-- The functor represented on points by a rational conjugate of a standard parabolic. -/
def standardFunctorAt (I : Finset D.chart.Roots) (x : D.chart.X) :=
  (GroupScheme.standardParabolic D.chart.i D.chart.ν (rootSet D.chart.i D.chart.ν I)).comap
    (D.chart.G.innerIso x⁻¹).hom

theorem mem_standardFunctorAt (I : Finset D.chart.Roots) (x y : D.chart.X) :
    y ∈ (D.standardFunctorAt I x).rationalPoints ↔ D.equiv y ∈ D.standardAt I x := by
  rw [standardFunctorAt, SubgroupFunctor.mem_rationalPoints_comap_innerIso_hom,
    inv_inv, equiv_mem_standardAt]

theorem standardFunctorAt_dynamic (I : Finset D.chart.Roots) (x : D.chart.X) :
    ∃ χ : (Gm S).toGrp ⟶ D.chart.G, D.standardFunctorAt I x = Dynamic.parabolic χ := by
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F D.chart.G D.chart.reductive
    D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic _
    (rootSet_subset D.chart.i D.chart.ν I)
  let e := D.chart.G.innerIso x⁻¹
  let χ := CommGroupScheme.groupHom ζ ≫ D.chart.i
  refine ⟨χ ≫ e.inv, ?_⟩
  rw [standardFunctorAt, (hcompare ζ hζ).1, Dynamic.parabolic_eq_comap_of_iso (χ ≫ e.inv) e,
    Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Equality of two conjugate parabolics on points determines the standard face. -/
theorem face_eq_of_standardAt_eq {I J : Finset D.chart.Roots} {x y : D.chart.X}
    (h : D.standardAt I x = D.standardAt J y) : I = J := by
  obtain ⟨χ,hχ⟩ := D.standardFunctorAt_dynamic I x
  obtain ⟨ψ,hψ⟩ := D.standardFunctorAt_dynamic J y
  have hp : (Dynamic.parabolic χ).rationalPoints = (Dynamic.parabolic ψ).rationalPoints := by
    rw [← hχ, ← hψ]
    ext t
    rw [D.mem_standardFunctorAt, D.mem_standardFunctorAt, h]
  have he := le_antisymm (D.dynamic_le hp.le) (D.dynamic_le hp.ge)
  obtain ⟨A, _, hA⟩ := (standardParabolicClassification F D.chart.G D.chart.reductive
    D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic).2 χ
  have hI := hA ⟨_, rootSet_subset D.chart.i D.chart.ν I⟩ ⟨x⁻¹, hχ.symm⟩
  have hJ := hA ⟨_, rootSet_subset D.chart.i D.chart.ν J⟩ ⟨y⁻¹, he.trans hψ.symm⟩
  have eq : rootSet D.chart.i D.chart.ν I = rootSet D.chart.i D.chart.ν J :=
    congrArg Subtype.val (hI.trans hJ.symm)
  exact Finset.Subset.antisymm ((rootSet_subset_iff _ _ I J).mp eq.le)
    ((rootSet_subset_iff _ _ J I).mp eq.ge)

namespace StandardFlags
variable {D} {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]
    {Idx : Type v} [Fintype Idx] (B : D.StandardFlags E Idx)

theorem index_eq_of_conjugate_eq {i j : Idx} {g h : G}
    (e : conjugateSubgroup g (B.P i) = conjugateSubgroup h (B.P j)) : i = j := by
  obtain ⟨x, rfl⟩ := D.equiv.surjective g
  obtain ⟨y, rfl⟩ := D.equiv.surjective h
  have eq : D.standardAt (B.face i) x = D.standardAt (B.face j) y := by
    rw [(B.atFace i).standardAt_eq, (B.atFace j).standardAt_eq]
    exact e
  have hp : B.P i = B.P j := by
    rw [← B.standardAt_face, ← B.standardAt_face, D.face_eq_of_standardAt_eq eq]
  by_contra hn
  obtain ⟨t, ht⟩ := B.separate i
  exact (ht i).mp (hp.symm ▸ (ht j).mpr hn) rfl

/-- The unique flag index of a maximal proper rational parabolic. -/
def maximalType (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) P) : Idx :=
  ((B.maximal_iff P).mp hP).choose

theorem maximalType_eq_iff (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) P)
    (i : Idx) : B.maximalType P hP = i ↔ ∃ g, P = conjugateSubgroup g (B.P i) := by
  have h : ∃ g, P = conjugateSubgroup g (B.P (B.maximalType P hP)) :=
    ((B.maximal_iff P).mp hP).choose_spec
  constructor
  · rintro rfl
    exact h
  · rintro ⟨g,hg⟩
    obtain ⟨x,hx⟩ := h
    exact B.index_eq_of_conjugate_eq (hx.symm.trans hg)

end StandardFlags
end CoTempered.RationalRealization

namespace EvenOrthogonal.MatrixModel.Split
open scoped Langlands.PadicField.CanonicalLocalField PadicPoints
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) {m : ℕ} {d : K.Carrierˣ}

/-- Distinct maximal isotropic completions give different conjugacy classes in SO. -/
theorem terminal_not_conjugate (hm : 0 < m) (z w : {a : K.Carrier // a ^ 2 = d.val})
    (hne : z ≠ w) (g h : points m d) :
    conjugateSubgroup g (standardParabolic K (terminalFlag m z)).P ≠
      conjugateSubgroup h (standardParabolic K (terminalFlag m w)).P := by
  intro he
  obtain ⟨b, hb⟩ := (side z).surjective w
  have ha : side z false = z := rfl
  have hnode : (Sum.inr false : Node m) = .inr b := by
    apply (standardFlags K hm z).index_eq_of_conjugate_eq (g := g) (h := h)
    change conjugateSubgroup g (standardParabolic K (terminalFlag m (side z false))).P =
      conjugateSubgroup h (standardParabolic K (terminalFlag m (side z b))).P
    rw [ha, hb]
    exact he
  exact hne (ha.symm.trans ((congrArg (side z) (Sum.inr.inj hnode)).trans hb))

end EvenOrthogonal.MatrixModel.Split
end Langlands.Endoscopy
