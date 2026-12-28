import Langlands.Endoscopy.Weighted.FacetInvariantLattice
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationReduction
import Langlands.GroupScheme.Rational.CoordinateCotangentWeights
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Inertia and twisted Frobenius on the torus of invariant directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.InvariantTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent Opposite
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "kbar" => AlgebraicClosure k
local notation "bc" => GroupScheme.baseChange (algebraBaseMap k kbar)
local notation "bcC" => CommGroupScheme.baseChange (algebraBaseMap k kbar)
local notation "β" G => Lie.affineBaseChangeEquiv k kbar G kbar

/-- Characters in chart coordinates separate points, even when reindexed by a tame operator. -/
theorem point_ext (C : SplitChart R k) (e : D.X ≃ₗ[ℤ] D.X)
    {z z' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp kbar}
    (h : ∀ χ, (Lie.characterValue (C.L.weight (e χ)) z : kbar) =
      (Lie.characterValue (C.L.weight (e χ)) z' : kbar)) : z = z' := by
  apply C.p.toSplitPinning.isSplitTorus.point_ext_characters
  intro ξ
  obtain ⟨χ, rfl⟩ := (e.trans C.L.weight).surjective ξ
  have he := Units.ext (h χ)
  unfold Lie.characterValue at he
  exact (Gm.affinePointsEquiv _).injective he

/-- Image of a point of the split torus in the pinned torus. -/
def imagePoint (C : SplitChart R k) (a : (bcC).obj S ⟶ C.p.toSplitPinning.torus)
    (z : GeometricLie.Points kbar S.toGrp) : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp kbar :=
  (β S.toGrp).symm z ≫ (CommGroupScheme.groupHom a).hom.hom

theorem value_imagePoint (C : SplitChart R k) (a : (bcC).obj S ⟶ C.p.toSplitPinning.torus)
    (q : D.X →ₗ[ℤ] characterLattice S)
    (ha : ∀ χ, a ≫ C.L.weight χ = characterLattice.baseChange (algebraBaseMap k kbar) S (q χ))
    (z : GeometricLie.Points kbar S.toGrp) (χ : D.X) :
    Lie.characterValue (C.L.weight χ) (imagePoint C a z) = Lie.characterValue (q χ) z := by
  have h := Lie.characterValue_baseChange k kbar (q χ) ((β S.toGrp).symm z)
  rw [MulEquiv.apply_symm_apply, ← ha] at h
  exact (Lie.characterValue_comp a (C.L.weight χ) ((β S.toGrp).symm z)).symm.trans h

variable [Finite k] {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

/-- The two point actions on the image are trivial inertia and ordinary Frobenius. -/
theorem actions (Γ : GeometricGrading t v w) (h : Γ.Standard)
    (a : (bcC).obj S ⟶ Γ.S.p.toSplitPinning.torus) (q : D.X →ₗ[ℤ] characterLattice S)
    (hq : ∀ τ χ, q (t.weight τ χ) = q χ)
    (ha : ∀ χ, a ≫ Γ.S.L.weight χ = characterLattice.baseChange (algebraBaseMap k kbar) S (q χ))
    (z : GeometricLie.Points kbar S.toGrp) :
    Γ.S.autPoints Γ.θ (Γ.S.point (imagePoint Γ.S a z)) = Γ.S.point (imagePoint Γ.S a z) ∧
    Γ.twistPoints (arithmeticFrobenius k • Γ.S.point (imagePoint Γ.S a z)) =
      Γ.S.point (imagePoint Γ.S a (arithmeticFrobenius k • z)) := by
  have hv := value_imagePoint Γ.S a q ha
  constructor
  · obtain ⟨τ, _, hτ⟩ := h.inertia
    obtain ⟨z', he, hc⟩ := hτ (imagePoint Γ.S a z)
    rw [he]
    apply congrArg Γ.S.point
    apply point_ext Γ.S (t.weight τ)
    intro χ
    rw [← hc χ, hv, hv, hq]
  · obtain ⟨z', he, hc⟩ := h.frobenius (imagePoint Γ.S a z)
    rw [he]
    apply congrArg Γ.S.point
    apply point_ext Γ.S (t.weight (frobeniusOperator k))
    intro χ
    rw [← hc χ, hv, hv, hq]
    exact congrArg Units.val
      (CoordinateWeights.characterValue_affineMap (arithmeticFrobenius k).toAlgHom (q χ) z).symm

/-- Inertia fixes the morphism into the geometric group, by reducedness of the torus. -/
theorem fixed (Γ : GeometricGrading t v w) (hS : IsSplitTorus S.toGrp)
    (a : (bcC).obj S ⟶ Γ.S.p.toSplitPinning.torus)
    (h : ∀ z : GeometricLie.Points kbar S.toGrp,
      Γ.S.autPoints Γ.θ (Γ.S.point (imagePoint Γ.S a z)) = Γ.S.point (imagePoint Γ.S a z)) :
    (CommGroupScheme.groupHom a ≫ Γ.S.p.toSplitPinning.inclusion) ≫ Γ.θ.asIso.hom =
      CommGroupScheme.groupHom a ≫ Γ.S.p.toSplitPinning.inclusion := by
  have : IsAffineHom ((bc).obj Γ.S.G).X.hom := by
    change IsAffineHom (Limits.pullback.snd Γ.S.G.X.hom (algebraBaseMap k kbar))
    infer_instance
  have : Smooth ((bcC).obj S).toGrp.X.hom := (hS.baseChange (algebraBaseMap k kbar)).smooth
  have : IsReduced ((bcC).obj S).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      kbar _ ((bcC).obj S).toGrp.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  let e : (algSpec (CommRingCat.of kbar)).obj (op (CommAlgCat.of (CommRingCat.of kbar) kbar)) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of kbar))) :=
    Over.homMk (𝟙 _) (by simp [algSpec_obj_hom, Algebra.algebraMap_self]; rfl)
  have hz := h ((β S.toGrp) (e ≫ z))
  simp only [SplitChart.autPoints, SplitChart.point, imagePoint, MulEquiv.symm_apply_apply] at hz
  have hz' := congrArg CommaMorphism.left ((β Γ.S.G).injective hz)
  apply Over.OverMorphism.ext
  simpa [e] using hz'

/-- A homomorphism fixed by inertia factors through the full geometric fixed group. -/
theorem factor (Γ : GeometricGrading t v w) (f : (bc).obj S.toGrp ⟶ (bc).obj Γ.S.G)
    (h : f ≫ Γ.θ.asIso.hom = f) : ∃ g : (bc).obj S.toGrp ⟶ Γ.C, g ≫ Γ.j = f := by
  have hf := Γ.fixed
  rw [FiniteOrderAction.rootsAction_fixedSubgroup] at hf
  have hr : SubgroupFunctor.range f ≤ endomorphismFixedSubgroup Γ.θ.asIso.hom := by
    intro T z hz
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hz
    change (y ≫ f.hom.hom) ≫ Γ.θ.asIso.hom.hom.hom = y ≫ f.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, h]
  exact ⟨hf.factorHom f hr, hf.factorHom_comp f hr⟩

end Langlands.Endoscopy.Weighted.Facet.InvariantTorus
