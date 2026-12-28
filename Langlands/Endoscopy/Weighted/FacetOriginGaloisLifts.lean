import Langlands.Endoscopy.Weighted.FacetOriginGaloisComparison
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms
import Langlands.GroupScheme.Rational.CharacterGaloisAction
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent

/-! # Integral lifts for the corrected Galois action at the origin -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
    {S : SplitChart R k} (M : C.OriginModel S) {t : Transport R k}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F

private theorem surjective_units (B : TameFrame A) :
    Function.Surjective (Units.map B.integerResidue.toMonoidHom).toAdditive := by
  intro u
  have hs : Function.Surjective B.integerResidue :=
    B.extensionIntegersResidue.surjective.comp IsLocalRing.residue_surjective
  obtain ⟨x, hx⟩ := hs (u.toMul : kbar)
  have hu : IsUnit x := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
    intro h
    apply u.toMul.ne_zero
    rw [← hx]
    change B.extensionIntegersResidue (IsLocalRing.residue O x) = 0
    rw [h, map_zero]
  refine ⟨Additive.ofMul hu.unit, ?_⟩
  apply Additive.toMul.injective
  exact Units.ext hx

/-- Lift the value homomorphism on the full character lattice through the
units of the valuation ring, and realize it by a torus point. -/
private theorem lift_torus (C : Chart R P)
    (z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    ∃ b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K, ∀ χ : D.X,
      B.ReducesTo (Lie.characterValue (C.L.weight χ) b : K)
        (Lie.characterValue (S.L.weight χ) z : kbar) := by
  let f : D.X →+ Additive kbarˣ :=
    { toFun := fun χ => Additive.ofMul (Lie.characterValue (S.L.weight χ) z)
      map_zero' := by rw [map_zero, Lie.characterValue_zero]; rfl
      map_add' := fun χ ψ => by
        change Additive.ofMul _ = Additive.ofMul
          (Lie.characterValue (S.L.weight χ) z * Lie.characterValue (S.L.weight ψ) z)
        apply congrArg Additive.ofMul
        rw [map_add]
        unfold Lie.characterValue
        rw [← map_mul]
        exact congrArg _ (comp_groupHom_add z _ _) }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Units.map B.integerResidue.toMonoidHom).toAdditive.toIntLinearMap f.toIntLinearMap
    (surjective_units B)
  let j := (Units.map (sepClosureIntegers F).subtype.toMonoidHom).toAdditive
  let φ := j.comp (g.comp C.L.weight.symm.toLinearMap).toAddMonoidHom
  obtain ⟨b, hb⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus φ
  refine ⟨b, fun χ => ?_⟩
  rw [hb]
  change B.ReducesTo ((g (C.L.weight.symm (C.L.weight χ))).toMul.val.val : K) _
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨(g χ).toMul.val.property, congrArg (fun u : Additive kbarˣ => (u.toMul : kbar))
    (LinearMap.congr_fun hg χ)⟩

private theorem point_commute (b c : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Commute (C.point b) (C.point c) := by
  unfold Commute SemiconjBy Chart.point
  simp only [mul_assoc, inv_mul_cancel_left]
  apply congrArg (C.g * ·)
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm b c]

private theorem torus_of_reduces
    {b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar}
    (hb : ∀ χ : D.X, B.ReducesTo (Lie.characterValue (C.L.weight χ) b : K)
      (Lie.characterValue (S.L.weight χ) z : kbar)) :
    ∃ x : M.model.integralSections,
      (sectionsEquiv C.G).symm (M.model.integralPointMap x) = C.point b ∧
      M.reduce x = S.point z := by
  obtain ⟨x, z', hx, hz, hx'⟩ := M.torus b (fun χ => (hb χ).choose)
  have he : z' = z := by
    apply S.torus_ext
    intro χ
    apply Units.ext
    exact (hz χ).choose_spec.symm.trans (hb χ).choose_spec
  subst z'
  exact ⟨x, (MulEquiv.symm_apply_eq _).mpr hx, hx'⟩

/-- Prescribed torus action on the special fibre gives pairs of integral
sections related by the corrected Galois action with the prescribed reductions. -/
theorem exists_isGaloisImage_torus {τ : TameOperator k} {σ : Gal(K/F)}
    (htC : C.Realizes t) (hσ : τ.RealizedBy B σ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G)
    (hΦ : ∀ z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ z' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        Φ (S.point z) = S.point z' ∧ ∀ χ : D.X,
          τ.gamma (Lie.characterValue (S.L.weight χ) z : kbar) =
            (Lie.characterValue (S.L.weight (t.weight τ χ)) z' : kbar)) :
    ∀ z, ∃ x y, M.IsGaloisImage σ (C.originCorrection h σ) x y ∧
      M.reduce x = S.point z ∧ M.reduce y = Φ (S.point z) := by
  intro z
  obtain ⟨z', hz', he⟩ := hΦ z
  obtain ⟨b, hb⟩ := lift_torus C z
  obtain ⟨b', eb, vb⟩ := htC.torus τ σ hσ b
  have hb' : ∀ χ : D.X, B.ReducesTo (Lie.characterValue (C.L.weight χ) b' : K)
      (Lie.characterValue (S.L.weight χ) z' : kbar) := by
    intro χ
    obtain ⟨ψ, rfl⟩ := (t.weight τ).surjective χ
    rw [← vb, ← he]
    exact OriginCoords.reduces_galois hσ (hb ψ)
  obtain ⟨x, hx, rx⟩ := M.torus_of_reduces hb
  obtain ⟨y, hy, ry⟩ := M.torus_of_reduces hb'
  refine ⟨x, y, ?_, rx, ry.trans hz'.symm⟩
  obtain ⟨h', eh, _⟩ := htC.torus τ σ hσ h
  have hc : Commute (C.originCorrection h σ) (C.point b') := by
    rw [originCorrection, eh]
    exact (point_commute h b').mul_left (point_commute h' b').inv_left
  unfold IsGaloisImage
  rw [hx, hy, eb, hc.eq, mul_inv_cancel_right]

open GaloisPointComparison

local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sections_galois (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal(K/F)) (s : rationalPoints (extG G)) :
    sectionsEquiv G (σ • (sectionsEquiv G).symm s) = rationalConjugate F K G σ s := by
  have e (z : rationalPoints (extG G)) :
      (sectionsEquiv G).symm z = baseChangeCoeffEquiv F K G z := by
    apply Over.OverMorphism.ext
    change (Lie.affineBaseChangeEquiv F K G K
      (AffineWeil.sectionsCoeffEquiv K (extG G) z)).left =
      (baseChangeCoeffEquiv F K G z).left
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
      baseChangeCoeffEquiv_left]
  apply (sectionsEquiv G).symm.injective
  rw [MulEquiv.symm_apply_apply, e, e]
  exact (baseChangeCoeffEquiv_rationalConjugate F K G σ s).symm

private theorem character_integral {τ : TameOperator k} {σ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ) (a : GeometricLie.Points K C.G)
    (s : rationalPoints (extG C.G))
    (hs : ∀ χ : rationalCharacters (extG C.G), (rationalCharacterEval χ s : K) ∈ O)
    (χ : rationalCharacters (extG C.G)) :
    (rationalCharacterEval χ
      (sectionsEquiv C.G (a * (σ • (sectionsEquiv C.G).symm s) * a⁻¹)) : K) ∈ O := by
  simp only [map_mul, map_inv, sections_galois, rationalCharacterEval_rationalConjugate]
  rw [mul_comm (rationalCharacterEval χ (sectionsEquiv C.G a)), mul_inv_cancel_right]
  let ψ := rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ
  have hr : B.ReducesTo (rationalCharacterEval ψ s : K)
      (B.integerResidue ⟨_, hs ψ⟩) := ⟨hs ψ, rfl⟩
  exact (OriginCoords.reduces_galois hσ hr).choose

private theorem adjoint_surjective (a : GeometricLie.Points K C.G) :
    Function.Surjective (GroupScheme.adjoint C.G K a) := by
  intro X
  refine ⟨GroupScheme.adjoint C.G K a⁻¹ X, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The torus shift carries Galois stability of the filtration at `v` to
stability under the corrected semilinear action at the origin. -/
private theorem corrected_bound {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (htC : C.Realizes t) (hv : t.Position v) (hh : C.Shift v h)
    (σ : Gal(K/F)) (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 0 (GroupScheme.adjoint C.G K (C.originCorrection h σ) (σ • X)) ↔
      C.splitBound 0 0 X := by
  obtain ⟨Y, rfl⟩ := adjoint_surjective (C.point h) X
  rw [originCorrection, OriginCoords.adjoint_shift, hh.splitBound_iff, hh.splitBound_iff]
  exact (htC.position_iff.mp hv) σ 0 Y

/-- The corrected Galois action preserves the integral sections at the origin.
The character condition is stable under permutation of the characters, and
the adjoint condition is stable by transport of the lattice. -/
theorem exists_isGaloisImage {τ : TameOperator k} {σ : Gal(K/F)} {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (htC : C.Realizes t) (hσ : τ.RealizedBy B σ) (hv : t.Position v) (hh : C.Shift v h) :
    ∀ x, ∃ y, M.IsGaloisImage σ (C.originCorrection h σ) x y := by
  intro x
  let s := M.model.integralPointMap x
  let g := (sectionsEquiv C.G).symm s
  let a := C.originCorrection h σ
  have hs := (M.mem_integralPoints s).mp ⟨x, rfl⟩
  have hi : sectionsEquiv C.G (a * (σ • g) * a⁻¹) ∈ M.model.integralPoints := by
    rw [M.mem_integralPoints, MulEquiv.symm_apply_apply]
    refine ⟨character_integral hσ a s hs.1, ?_⟩
    intro X
    obtain ⟨Y, rfl⟩ := adjoint_surjective a X
    obtain ⟨Z, rfl⟩ : ∃ Z, σ • Z = Y := ⟨σ⁻¹ • Y, smul_inv_smul σ Y⟩
    have hn : σ • GroupScheme.adjoint C.G K g Z =
        GroupScheme.adjoint C.G K (σ • g) (σ • Z) := adjoint_naturality C.G σ.toAlgHom g Z
    rw [OriginCoords.conj_adjoint, ← hn, corrected_bound htC hv hh, corrected_bound htC hv hh]
    exact hs.2 Z
  obtain ⟨y, hy⟩ := hi
  exact ⟨y, (MulEquiv.symm_apply_eq _).mpr hy⟩

variable {τ : TameOperator k} {σ : Gal(SeparableClosure F/F)} {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
    (htC : C.Realizes t) (hσ : τ.RealizedBy B σ) (hv : t.Position v) (hh : C.Shift v h)

/-- Galois transport of integral sections with the correction for the shift
from `v` to the origin. -/
def correctedGalois : M.model.integralSections →* M.model.integralSections :=
  M.integralGalois σ (C.originCorrection h σ) (M.exists_isGaloisImage htC hσ hv hh)

theorem isGaloisImage_correctedGalois (x : M.model.integralSections) :
    M.IsGaloisImage σ (C.originCorrection h σ) x (M.correctedGalois htC hσ hv hh x) :=
  (M.exists_isGaloisImage htC hσ hv hh x).choose_spec

end Langlands.Endoscopy.Weighted.Facet.Chart.OriginModel
