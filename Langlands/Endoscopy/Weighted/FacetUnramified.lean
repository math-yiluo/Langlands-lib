import Langlands.Endoscopy.Weighted.FacetInitial
import Langlands.Endoscopy.Weighted.PinnedCellProof
import Langlands.Endoscopy.Weighted.TameOperatorProof

/-! # The unramified test chart at the original pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u u' g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

local notation "K" => SeparableClosure F

/-- Keep the given ambient pinning, with unit scaling and the identity
    conjugator. The chart used for an orbit can be chosen independently. -/
def testData (P : TameGrading B) (C : LocalLevi π ρ S) : PinnedData (Set.univ : Set D.I) P where
  G := C.G
  redG := C.redG
  p := C.Q
  L := C.A
  g := 1
  m := (pinnedCell K _ C.Q.toSplitPinning C.weylG (fun _ => 1) (by simp)).1.some

theorem exists_realizedBy (B : TameFrame A) (τ : TameOperator k) :
    ∃ σ : Gal(K/F), τ.RealizedBy B σ := by
  obtain ⟨s, hs⟩ := B.exists_realizes τ
  exact ⟨s.liftNormal K, s, hs, fun z => AlgEquiv.liftNormal_commutes s K z⟩

private theorem reduce_unit (P : TameGrading B) :
    P.graded.reduce 0 ⟨1, (P.graded.mem_piece _ _).mpr (by simp)⟩ = 1 := by
  have hp := CharP.char_is_prime k (ringChar k)
  have ht : ¬ ringChar k ∣ (0 : ℚ).den := by simp [hp.ne_one]
  obtain ⟨hx, he⟩ := P.reduce_eq 0 ht ⟨1, (P.graded.mem_piece _ _).mpr (by simp)⟩
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← he, map_one B.residue.symm, map_one (fixedFieldResidueInclusion F)]
  have h : (⟨(1 : B.tameField).val / B.power 0 ht, hx⟩ : sepClosureIntegers F) = 1 := by
    apply Subtype.ext
    simp [TameFrame.power]
  exact (congrArg (IsLocalRing.residue (sepClosureIntegers F)) h).trans (map_one _)

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {π' : UnramifiedQuotient F' Γ}

/-- The two identity corrections have matching graded terms in every character. -/
theorem testData_matched (C : LocalLevi π ρ S) (E : LocalLevi π' ρ S)
    (b : C.Q.base.support ≃ E.Q.base.support)
    (hi : ∀ a : C.Q.base.support, C.A.index a.val = E.A.index (b a).val)
    (hπ : B.MatchesQuotient π.proj π₀) (hπ' : B'.MatchesQuotient π'.proj π₀) :
    (testData P C).Matched (testData Q E) b := by
  apply PinnedData.Matched.of_compatible C.ambient E.ambient hπ hπ' hi
  refine ⟨fun σ _ => ?_, fun σ _ => ?_, ?_⟩
  · change σ • (1 : GeometricLie.Points K C.G) = 1
    rw [smul_one]
  · change σ • (1 : GeometricLie.Points (SeparableClosure F') E.G) = 1
    rw [smul_one]
  intro τ σ σ' _ _
  refine ⟨1, 1, [], ?_, ?_, ?_⟩
  · simp [testData, MonObj.one_comp]
    exact MulEquiv.map_one _
  · simp [testData, MonObj.one_comp]
    exact MulEquiv.map_one _
  · intro χ
    refine ⟨1, 1, ?_, ?_, ?_⟩
    · rw [Lie.characterValue, MonObj.one_comp, map_one]
      rfl
    · rw [Lie.characterValue, MonObj.one_comp, map_one]
      rfl
    · exact SameGradedTerm.of_nonzero one_ne_zero (reduce_unit P) (reduce_unit Q)

/-- The weight formula specializes to the finite unramified action. -/
theorem testData_weight (C : LocalLevi π ρ S) (hπ : B.MatchesQuotient π.proj π₀)
    {t : Transport (Set.univ : Set D.I) k} (h : (testData P C).WeightFormula t)
    (τ : TameOperator k) (χ : D.X) : t.weight τ χ = (ρ (π₀ τ.gamma)).weightEquiv χ := by
  obtain ⟨σ, hs⟩ := exists_realizedBy B τ
  have he := h τ σ hs 1 [] (by simp [testData, MonObj.one_comp]; exact MulEquiv.map_one _) χ
  obtain ⟨s, hr, eq⟩ := hs
  apply C.A.weight.injective
  rw [show simpleWord (testData P C).p.toSplitPinning [] = 1 from rfl, one_smul] at he
  change C.A.weight (t.weight τ χ) = (C.Q.galoisAction σ).weightEquiv (C.A.weight χ) at he
  rw [C.ambient.action, hπ σ τ s hr eq] at he
  exact he

end Langlands.Endoscopy.Weighted.Facet
