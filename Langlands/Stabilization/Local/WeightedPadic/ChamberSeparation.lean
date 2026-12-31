import Langlands.Stabilization.Local.WeightedPadic.DynamicChamber
import Langlands.Stabilization.Local.WeightedPadic.WallDirections
import Langlands.GroupScheme.Rational.RootSubgroupRationalNontrivial
import Langlands.GroupScheme.Rational.NonnegativeRootParabolicGeneration
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof

/-! # Recovering chamber signs from rational radical points -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GMFamily Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u b
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {i : T.toGrp ⟶ G} {f : B →ₗ[ℝ] V T} {R P Q : Finset B} {a : Submodule ℝ B}
  {ξ ψ : cocharacterLattice T}

/-- For a relative root, its entire rational root subgroup lies in the dynamic
radical exactly when the cocharacter pairs positively with the root. -/
theorem positive_iff_rootPoints_le (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) (ξ : cocharacterLattice T) :
    0 < latticePairing T α ξ ↔
      (RelativeRoot.subgroup i α).carrier (Over.mk (𝟙 _)) ≤
        (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) := by
  have := hG.smooth
  have := hG.connectedSpace
  constructor
  · exact fun h => RelativeRoot.subgroup_le_dynamicUnipotent i ξ h _
  intro h
  by_contra! hn
  obtain ⟨x, hx, hx1⟩ := RelativeRoot.exists_rootPoint_actual hi.isSplitSubtorus.1 i hα
  have hneg : 0 ≤ latticePairing T α (-ξ) := by rw [map_neg]; exact neg_nonneg.mpr hn
  have hp := RelativeRoot.subgroup_le_dynamicParabolic_of_nonneg i hi.isSplitSubtorus
    (-ξ) α (mem_relativeRoots.mp hα).1 hneg _ hx
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply hx1
  apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
    (CommGroupScheme.groupHom (-ξ) ≫ i) _ hp
  rw [← groupHom_neg_comp_eq_oppositeCocharacter i (-ξ), neg_neg]
  exact h hx

/-- Relative roots detected by containment of their rational root groups in `U`. -/
def radicalRootSet (i : T.toGrp ⟶ G) (U : Subgroup (rationalPoints G)) :
    Set (characterLattice T) :=
  {α | α ∈ relativeRoots i ∧ (RelativeRoot.subgroup i α).carrier (Over.mk (𝟙 _)) ≤ U}

namespace RealizesRootSet

theorem mem_radicalRootSet (hξ : RealizesRootSet i f P ξ)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    α ∈ radicalRootSet i
      ((Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _))) ↔
      apartmentRoot f α ∈ P := by
  simp only [radicalRootSet, Set.mem_ofPred_eq, hα, true_and,
    ← positive_iff_rootPoints_le hG hi hα, hξ α hα]

theorem unipotent_eq (hξ : RealizesRootSet i f P ξ) (hψ : RealizesRootSet i f P ψ)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i) =
      Dynamic.unipotent (CommGroupScheme.groupHom ψ ≫ i) := by
  apply le_antisymm
  · apply (relativeRootSignInclusions F G hG T i hi ξ ψ).2
    exact fun α hα => (hξ α hα).trans (hψ α hα).symm |>.mp
  · apply (relativeRootSignInclusions F G hG T i hi ψ ξ).2
    exact fun α hα => (hψ α hα).trans (hξ α hα).symm |>.mp

theorem parabolic_eq (hξ : RealizesRootSet i f P ξ) (hψ : RealizesRootSet i f P ψ)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i) =
      Dynamic.parabolic (CommGroupScheme.groupHom ψ ≫ i) := by
  have hn (α : characterLattice T) (hα : α ∈ relativeRoots i) :
      0 ≤ latticePairing T α ξ ↔ 0 ≤ latticePairing T α ψ := by
    have h := relativeRootNegation F G hG T i hi α hα
    rw [← not_lt, ← not_lt (a := latticePairing T α ψ)]
    apply not_congr
    simpa only [map_neg, LinearMap.neg_apply, neg_pos] using
      (hξ (-α) h).trans (hψ (-α) h).symm
  exact le_antisymm
    ((relativeRootSignInclusions F G hG T i hi ξ ψ).1.mpr (fun α h => (hn α h).mp))
    ((relativeRootSignInclusions F G hG T i hi ψ ξ).1.mpr (fun α h => (hn α h).mpr))

/-- The realized chamber can be read off from the radical on rational points. -/
theorem eq_of_points (hξ : RealizesRootSet i f P ξ) (hψ : RealizesRootSet i f Q ψ)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hR : ApartmentRootImage i f R)
    (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a)
    (he : (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).carrier (Over.mk (𝟙 _)) =
      (Dynamic.unipotent (CommGroupScheme.groupHom ψ ≫ i)).carrier (Over.mk (𝟙 _))) : P = Q := by
  ext x
  by_cases hx : x ∈ R
  · obtain ⟨α, hα, rfl⟩ := (hR x).mp hx
    rw [← hξ.mem_radicalRootSet hG hi hα, ← hψ.mem_radicalRootSet hG hi hα, he]
  · obtain ⟨p, _, rfl⟩ := mem_parabolics_iff.mp hP
    obtain ⟨q, _, rfl⟩ := mem_parabolics_iff.mp hQ
    simp only [mem_posSet, hx, false_and]

end RealizesRootSet

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X M : SourceSpace F} {j : M.G ⟶ X.G} {z : rationalPoints X.G} {t : T.toGrp ⟶ X.G}

/-- Cocharacters with the same positive set give isomorphic parabolics over the ambient group. -/
theorem SchemeParabolic.IsDynamic.iso_of_signs {A : SchemeParabolic X M j z}
    (hA : A.IsDynamic (CommGroupScheme.groupHom ξ ≫ t)) (hi : IsMaximalSplitTorus t)
    (hξ : RealizesRootSet t f P ξ) (hψ : RealizesRootSet t f P ψ)
    (J : LeviCoordinates X.α M.α)
    (hJ : (Dynamic.parabolic (CommGroupScheme.groupHom ψ ≫ t)).IsRepresentedBy J.incl) :
    ∃ e : A.P ≅ J.P, e.hom ≫ J.incl = A.incl := by
  rw [← hξ.parabolic_eq hψ X.D.reductive hi] at hJ
  exact ⟨_, hA.parabolic.isoOfIsRepresentedBy_hom_comp hJ⟩

/-- A family representing the dynamic subgroups for all chambers has pairwise
 distinct rational radicals. -/
theorem SchemeParabolic.IsDynamic.injective {A : ↥(parabolics R a) → SchemeParabolic X M j z}
    {ν : ↥(parabolics R a) → cocharacterLattice T}
    (hA : ∀ U, (A U).IsDynamic (CommGroupScheme.groupHom (ν U) ≫ t))
    (hi : IsMaximalSplitTorus t) (hR : ApartmentRootImage t f R)
    (hs : ∀ U, RealizesRootSet t f U.val (ν U)) :
    Function.Injective fun U => (A U).points := by
  intro U V h
  apply Subtype.ext
  exact (hs U).eq_of_points (hs V) X.D.reductive hi hR U.property V.property
    ((hA U).points.symm.trans (h.trans (hA V).points))

end Langlands.Stabilization.Local.WeightedPadic
