import Langlands.Endoscopy.Weighted.DiagramMatchingBounds
import Langlands.Endoscopy.Weighted.DiagramCenterCharacters
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.SplitExistence.ShortRoots
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Absolute.CartanPointsDecomposition

/-! # The dimension bound from the endoscopic root norms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramReference
open GroupScheme GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

section Split
variable {k : Type} [Field k] [IsAlgClosed k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {t : T.toGrp ⟶ G} {u : U.toGrp ⟶ H}

private theorem injective_pull (hU : IsSplitTorus U.toGrp) (f : T.toGrp ⟶ U.toGrp)
    (hf : Function.Surjective (rationalPoints.map f)) :
    Function.Injective (characterLattice.comapHom f) := by
  have := hU.smooth
  have := hU.isAffineHom
  have : IsReduced U.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ U.toGrp.X.hom
  intro χ ψ he
  have h : (CommGroupScheme.groupHom χ).hom.hom = (CommGroupScheme.groupHom ψ).hom.hom := by
    apply hom_ext_rationalPoints
    intro y
    obtain ⟨x, rfl⟩ := hf y
    rw [rationalPoints.map_apply, Category.assoc, Category.assoc]
    exact congrArg (fun a : characterLattice T => x ≫ (CommGroupScheme.groupHom a).hom.hom) he
  apply CommGroupScheme.hom_ext_points
  intro A x
  exact congrArg (x ≫ ·) h

/-- A choice of preimage root for each endoscopic root. The norm and
its double cannot both occur for the same preimage, by reducedness. -/
def rootEmbedding {I J : Type} (P : RootDatum I (characterLattice T) (cocharacterLattice T))
    (R : RootDatum J (characterLattice U) (cocharacterLattice U)) [R.IsReduced]
    (f : characterLattice U →+ characterLattice T) (hf : Function.Injective f)
    (N : characterLattice T → characterLattice T)
    (hn : ∀ j, ∃ i, f (R.root j) = N (P.root i) ∨ f (R.root j) = 2 • N (P.root i)) :
    J ↪ I := by
  choose r hr using hn
  refine ⟨r, ?_⟩
  intro j j' h
  have h₁ := hr j
  rw [h] at h₁
  rcases h₁ with hj | hj <;> rcases hr j' with hj' | hj'
  · exact R.root.injective (hf (hj.trans hj'.symm))
  · apply False.elim
    apply SplitExistence.root_ne_two_smul (P := R) j j'
    apply hf
    rw [map_zsmul, hj, hj', two_zsmul, two_nsmul]
  · apply False.elim
    apply SplitExistence.root_ne_two_smul (P := R) j' j
    apply hf
    rw [map_zsmul, hj, hj', two_zsmul, two_nsmul]
  · exact R.root.injective (hf (hj.trans hj'.symm))

private theorem dimension_le (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (ht : IsMaximalTorus t) (hu : IsMaximalTorus u)
    (f : T.toGrp ⟶ U.toGrp) (hf : Function.Surjective (rationalPoints.map f))
    (N : characterLattice T → characterLattice T)
    (hn : ∀ χ ∈ roots u, ∃ α ∈ roots t,
      characterLattice.comapHom f χ = N α ∨ characterLattice.comapHom f χ = 2 • N α) :
    Module.finrank k (Additive (lieKernel H k)) ≤ Module.finrank k (Additive (lieKernel G k)) := by
  have hT := ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hU := hu.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have := hT.isAffineHom
  have := hU.isAffineHom
  obtain ⟨I, _, P, hP, _⟩ := rootDatumExistence k G hG T hT t ht
  obtain ⟨J, _, R, hR, hred⟩ := rootDatumExistence k H hH U hU u hu
  have hinj := injective_pull hU f hf
  have hroot : Nat.card J ≤ Nat.card I := by
    refine Nat.card_le_card_of_injective _ (rootEmbedding P R _ hinj N ?_).injective
    intro j
    obtain ⟨α, hα, h⟩ := hn (R.root j) (hR.2.1 ▸ Set.mem_range_self j)
    rw [← hP.2.1] at hα
    obtain ⟨i, rfl⟩ := hα
    exact ⟨i, h⟩
  rw [hR.finrank_lie_eq_torus_add_card hH hU hu, hP.finrank_lie_eq_torus_add_card hG hT ht]
  refine Nat.add_le_add ?_ hroot
  change Lie.dimension U.toGrp ≤ Lie.dimension T.toGrp
  rw [← hU.finrank_characterLattice_eq_lieDimension, ← hT.finrank_characterLattice_eq_lieDimension]
  obtain ⟨A, _, ⟨e⟩⟩ := hT
  let eT : characterLattice T ≃ₗ[ℤ] (A → ℤ) :=
    ((characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).trans
      (splitTorus.characterLatticeEquiv k A)).toIntLinearEquiv
  let : Module.Finite ℤ (characterLattice T) := Module.Finite.equiv eT.symm
  exact LinearMap.finrank_le_finrank_of_injective (f := (characterLattice.comapHom f).toIntLinearMap) hinj

end Split

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (D : DiagramReference F)

local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (baseMap F (SeparableClosure F))

local instance : IsAffineHom D.G.X.hom := D.redG.isAffineHom
local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

theorem dimension_le_of_norms (hn : D.HasRootNorms) :
    Module.finrank F (Additive (lieKernel D.H F)) ≤ Module.finrank F (Additive (lieKernel D.G F)) := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  have := D.redG.smooth
  have := D.redH.smooth
  have hG := D.redG.baseChange_of_algebraicExtension (K := Ω)
  have hH := D.redH.baseChange_of_algebraicExtension (K := Ω)
  have := hG.isAffineHom
  have := hH.isAffineHom
  have ht := (maximalTorusBaseChange F Ω _ _ D.t D.maxT.1 D.maxT.2.1).mp D.maxT
  have hu := (maximalTorusBaseChange F Ω _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  have hs : Function.Surjective (rationalPoints.map D.ξ) := by
    intro y
    obtain ⟨x, hx⟩ := D.quotient.1 (baseChangeCoeffEquiv F Ω D.U.toGrp y)
    exact ⟨(baseChangeCoeffEquiv F Ω D.T.toGrp).symm x,
      (baseChangeCoeffEquiv F Ω D.U.toGrp).injective hx⟩
  rw [← TorusExistence.finrank_lieKernel_baseChange D.H Ω,
    ← TorusExistence.finrank_lieKernel_baseChange D.G Ω]
  exact dimension_le (T := (𝕋).obj D.T) (U := (𝕋).obj D.U) hG hH ht hu D.ξ hs D.orbitNorm hn

theorem bounds_of_norms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {Y : Type*} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
    {m : D.G ⟶ G} (T : TwistedLeviModel A U m) (hn : D.HasRootNorms) :
    WaldspurgerGroupBound F D.G ∧ WaldspurgerGroupBound F D.H := by
  have := T.isConnectedReductive_ambient.smooth
  have : IsClosedImmersion m.hom.hom.left := T.isClosedSubgroup_hom
  have : Mono m.hom.hom := T.isClosedSubgroup_hom.mono_overHom
  exact D.bounds_of_dimension_le T ((D.dimension_le_of_norms hn).trans
    (LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective m F)))

end Langlands.Endoscopy.Weighted.DiagramReference
