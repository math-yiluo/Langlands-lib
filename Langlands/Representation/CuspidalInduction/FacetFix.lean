import Langlands.Representation.CuspidalInduction.Position

/-! Monotonicity of the connected point group along original closed
facets and the resulting pointwise fixed vectors of the linear action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
variable {Z : D.CentralizerFiltration} (h : RootMotion.RootData Z) {x y : D.Apartment}
variable (tr : Transport D)
include h tr

theorem incident (face : x ∈ facetClosure D.affineRoots y) :
    K D (D.apartmentMap y) ≤ K D (D.apartmentMap x) := by
  rw [tr.standard,tr.standard]
  exact RootMotion.parahoric_face h face

/-- Move the standard apartment to a common apartment by an element
of the connected fixer of y. Incidence then forces it to fix x too. -/
theorem through (face : x ∈ facetClosure D.affineRoots y)
    (z : D.ReducedBuilding) :
    ∃ B, D.IsApartment B ∧ D.apartmentMap x ∈ B ∧
      D.apartmentMap y ∈ B ∧ z ∈ B := by
  obtain ⟨B,hB,by',bz⟩ := tr.common (D.apartmentMap y) z
  obtain ⟨g,hg,eq,_⟩ := carries tr D.isApartment_apartmentImage hB ⟨⟨y,rfl⟩,by'⟩
  refine ⟨B,hB,?_,by',bz⟩
  rw [← eq]
  exact ⟨D.apartmentMap x,⟨x,rfl⟩,((belongs D).mp (incident h tr face hg)).2⟩

theorem distinct_rep (face : x ∈ facetClosure D.affineRoots y)
    {m : rationalPoints G} (hm : m ∈ K D (D.apartmentMap x))
    (ne : m • D.apartmentMap y ≠ D.apartmentMap y) :
    let X := D.apartmentMap x
    let Y := D.apartmentMap y
    ∃ n : normalizerPoints D.i, n.val ∈ K D X ∧ n • x = x ∧ n • y ≠ y ∧
      (∃ a ∈ two D X Y, D.apartmentMap (n • y) = a • (m • Y)) ∧
      ∃ d ∈ two D X Y, ∃ e ∈ two D X Y, d*n.val*e = m := by
  obtain ⟨B,hB,bx,by',bz⟩ := through h tr face (m • D.apartmentMap y)
  obtain ⟨n,hn,fix,⟨a,ha,_,eq⟩,dc⟩ := standard_rep tr hB bx by' hm bz
  refine ⟨n,hn,fix,?_,⟨a,ha,eq⟩,dc⟩
  intro nfix
  apply ne
  apply MulAction.injective a
  dsimp only
  rw [← eq,nfix,(in_two.mp ha).2]

theorem pair_eq (face : x ∈ facetClosure D.affineRoots y) :
    two D (D.apartmentMap x) (D.apartmentMap y) =
      K D (D.apartmentMap y) := by
  apply le_antisymm
  · exact fun _ ha => ⟨ha.1.1,ha.2⟩
  exact le_inf (incident h tr face) inf_le_right

theorem fixes_facet (n : normalizerPoints D.i)
    (hn : n.val ∈ K D (D.apartmentMap x))
    (face : y ∈ facetClosure D.affineRoots x) : n • y = y := by
  apply tr.injective
  rw [← D.normalizer_smul_apartmentMap]
  exact ((belongs D).mp (incident h tr face hn)).2

omit h tr in
theorem displacement (n : normalizerPoints D.i) (fix : n • x = x)
    (y : D.Apartment) :
    translationAction D.i n (y -ᵥ x) = (n • y) -ᵥ x := by
  change (D.normalizerAction n).toAffineMap.linear (y -ᵥ x) = _
  rw [AffineMap.linear_apply_vsub]
  change n • y -ᵥ n • x = _
  rw [fix]

theorem fixes_vector (n : normalizerPoints D.i)
    (hn : n.val ∈ K D (D.apartmentMap x))
    (face : y ∈ facetClosure D.affineRoots x) :
    translationAction D.i n (y -ᵥ x) = y -ᵥ x := by
  rw [displacement n (fixes_facet h tr n hn (mem_facetClosure_self _ _)),
    fixes_facet h tr n hn face]

end CuspidalInduction.Connected
