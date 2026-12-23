import Langlands.Endoscopy.Weighted.AssociatedExponential
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Lie.CocharacterTangent
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationReduction
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.Ngo.ToralStabilizerCoordinates

/-! # Rigidity of polynomial curves with common adjoint action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.CoordinateWeights
open scoped CategoryTheory.MonObj Polynomial

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CurveRigidity

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "actT" => AutomorphicAction.conjugation p.inclusion
local notation "iT" => p.inclusion.hom.hom
local notation "Tor" => p.torus.toGrp
local notation "R" => CommRingCat.of K

/-- Each root can be tested on its own coroot tangent. -/
private theorem root_zero (h₂ : (2 : K) ≠ 0) {g : Lie.AffinePoints G K}
    (hg : adjoint G K g = 1) (i : p.rootIndex) {z : CharacterUnits.Coord G}
    (hz : z ∈ CoordinateWeights.weightSpace actT (p.rootDatum.root i)) :
    Lie.pointCoordinates G g z = 0 := by
  let ξ := Lie.cocharacterTangent (p.rootDatum.coroot i)
  have hf : adjoint G K g (toralVector p ξ) = toralVector p ξ := by
    rw [hg, Module.End.one_apply]
  have h := hz (DualNumber K) ξ.val (Lie.constant G g)
  rw [AutomorphicAction.conjugation_act, (ToralStabilizer.commute_constant p hf).eq,
    mul_inv_cancel_right, Lie.constant, Lie.pointCoordinates_naturality, AlgHom.comp_apply] at h
  have hs := congrArg (fun a : DualNumber K => a.snd) h
  have hu : IsUnit (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber K).snd := by
    dsimp only [ξ]
    rw [Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1,
      p.rootDatum.root_coroot_two, Int.cast_ofNat]
    exact isUnit_iff_ne_zero.mpr h₂
  apply hu.mul_left_cancel
  simpa [TrivSqZeroExt.snd_mul, mul_comm] using hs.symm

private theorem polynomial_root_zero [Infinite K] (h₂ : (2 : K) ≠ 0)
    {q : Lie.AffinePoints G K[X]}
    (hq : ∀ a : K, adjoint G K (Lie.affineMap G (Polynomial.aeval a) q) = 1)
    (i : p.rootIndex) {z : CharacterUnits.Coord G}
    (hz : z ∈ CoordinateWeights.weightSpace actT (p.rootDatum.root i)) :
    Lie.pointCoordinates G q z = 0 := by
  apply Polynomial.funext
  intro a
  have he := root_zero p h₂ (hq a) i hz
  rw [Lie.pointCoordinates_naturality, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at he
  rw [he, Polynomial.eval_zero]

omit [IsAffineHom G.X.hom] in
private theorem torus_constant {S : CommGroupScheme (Spec (CommRingCat.of K))}
    (hs : IsSplitTorus S.toGrp) (t : Lie.AffinePoints S.toGrp K[X]) (a : K) :
    Lie.affineMap S.toGrp (Polynomial.aeval a) t =
      Lie.affineMap S.toGrp (Polynomial.aeval (0 : K)) t := by
  apply IsSplitTorus.point_ext_characters (T := S) hs
  intro χ
  apply (Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)).injective
  change Lie.characterValue χ (Lie.affineMap S.toGrp (Polynomial.aeval a) t) =
    Lie.characterValue χ (Lie.affineMap S.toGrp (Polynomial.aeval (0 : K)) t)
  rw [characterValue_affineMap, characterValue_affineMap]
  apply Units.ext
  change Polynomial.aeval a (Lie.characterValue χ t : K[X]) =
    Polynomial.aeval (0 : K) (Lie.characterValue χ t : K[X])
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (Lie.characterValue χ t).isUnit
  rw [← hc, Polynomial.aeval_C, Polynomial.aeval_C]

section PolynomialTest

variable {B : Type u} [CommRing B] [Algebra K B]

private theorem reduction {x : Lie.AffinePoints G B[X]}
    (hx : Lie.affineMap G ((Polynomial.aeval (0 : B)).restrictScalars K) x = 1)
    (z : CharacterUnits.Coord G) (hz : z ∈ augmentationIdeal G) :
    Lie.pointCoordinates G x z ∈ Ideal.span {Polynomial.X} := by
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_aeval_zero]
  change Lie.coordinateOrigin G z = 0 at hz
  let e : B[X] →ₐ[K] B := (Polynomial.aeval (0 : B)).restrictScalars K
  change e (Lie.pointCoordinates G x z) = 0
  rw [← AlgHom.comp_apply, ← Lie.pointCoordinates_naturality G e x, hx,
    Lie.pointCoordinates_one, AlgHom.comp_apply, hz, map_zero]

/-- Agreement on root and zero weights lifts to every order in the parameter. -/
private theorem polynomial_commute (x : Lie.AffinePoints G B[X])
    (hx : Lie.affineMap G ((Polynomial.aeval (0 : B)).restrictScalars K) x = 1)
    (hr : ∀ i, ∀ z ∈ CoordinateWeights.weightSpace actT (p.rootDatum.root i),
      Lie.pointCoordinates G x z = 0) (s : Lie.AffinePoints Tor B[X]) :
    Commute (s ≫ iT) x := by
  let b := AutomorphicAction.conjugation p.inclusion
  have hb : Lie.affineMap G ((Polynomial.aeval (0 : B)).restrictScalars K) (b.act s x) = 1 := by
    dsimp only [b]
    rw [AutomorphicAction.conjugation_act, map_mul, map_mul, map_inv,
      hx, mul_one, mul_inv_cancel]
  have he : b.act s x = x := by
    apply (Lie.pointCoordinates G).injective
    apply DFunLike.ext
    intro z
    apply sub_eq_zero.mp
    ext n
    rw [Polynomial.coeff_zero]
    refine Polynomial.X_pow_dvd_iff.mp ?_ n (Nat.lt_succ_self n)
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    refine ToralStabilizer.difference_mem_pow p _ _ _ (reduction hb) (reduction hx) ?_ ?_ _ z
    · intro y hy
      rw [hy B[X] s x, Lie.characterValue_zero, Units.val_one, one_mul]
    · intro i y hy
      rw [hy B[X] s x, hr i y hy, mul_zero]
  dsimp only [b] at he
  rw [AutomorphicAction.conjugation_act] at he
  exact mul_inv_eq_iff_eq_mul.mp he

/-- Extend the curve to `B[X]`, commute there and evaluate at the given argument. -/
private theorem commute_specialization [Infinite K] (h₂ : (2 : K) ≠ 0)
    {q : Lie.AffinePoints G K[X]} (h₀ : Lie.affineMap G (Polynomial.aeval (0 : K)) q = 1)
    (hq : ∀ a : K, adjoint G K (Lie.affineMap G (Polynomial.aeval a) q) = 1)
    (f : K[X] →ₐ[K] B) (s : Lie.AffinePoints Tor B) :
    Commute (Lie.affineMap G f q) (s ≫ iT) := by
  let j : K[X] →ₐ[K] B[X] := Polynomial.aeval Polynomial.X
  let c := IsScalarTower.toAlgHom K B B[X]
  let ev (b : B) : B[X] →ₐ[K] B := (Polynomial.aeval b).restrictScalars K
  have h0j : (ev 0).comp j = (Algebra.ofId K B).comp (Polynomial.aeval (0 : K)) := by
    apply Polynomial.algHom_ext
    simp only [ev, j, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_X,
      map_zero]
  have h0 : Lie.affineMap G (ev 0) (Lie.affineMap G j q) = 1 := by
    rw [← Lie.affineMap_comp, h0j, Lie.affineMap_comp, h₀, map_one]
  have hc := polynomial_commute p (Lie.affineMap G j q) h0 (by
    intro i z hz
    rw [Lie.pointCoordinates_naturality, AlgHom.comp_apply,
      polynomial_root_zero p h₂ hq i hz, map_zero]) (Lie.affineMap Tor c s)
  have hj : (ev (f Polynomial.X)).comp j = f := by
    apply Polynomial.algHom_ext
    simp only [ev, j, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_X]
  have he : (ev (f Polynomial.X)).comp c = AlgHom.id K B := by
    ext b
    change Polynomial.aeval (f Polynomial.X) (Polynomial.C b) = b
    exact Polynomial.aeval_C _ _
  have hm := hc.symm.map (Lie.affineMap G (ev (f Polynomial.X)))
  have hi (t : Lie.AffinePoints Tor B[X]) :
      Lie.affineMap G (ev (f Polynomial.X)) (t ≫ iT) =
        Lie.affineMap Tor (ev (f Polynomial.X)) t ≫ iT := by
    rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  rwa [hi, ← Lie.affineMap_comp, ← Lie.affineMap_comp, hj, he, Lie.affineMap_id] at hm

end PolynomialTest

/-- The self-centralizer theorem gives a torus point over the polynomial ring. -/
private theorem factor [Infinite K] (h₂ : (2 : K) ≠ 0)
    {q : Lie.AffinePoints G K[X]} (h₀ : Lie.affineMap G (Polynomial.aeval (0 : K)) q = 1)
    (hq : ∀ a : K, adjoint G K (Lie.affineMap G (Polynomial.aeval a) q) = 1) :
    ∃ t : Lie.AffinePoints Tor K[X], t ≫ iT = q := by
  let := p.isSplitTorus.isAffineHom
  apply (SubgroupFunctor.mem_range (f := p.inclusion) (x := q)).mp
  rw [← maximalTorusCentralizer K G p.isConnectedReductive _ _ p.isMaximalTorus]
  intro V a s
  let B : CommAlgCat R := unop ((algΓ R).obj V)
  let f : K[X] →ₐ[K] B := (((algΓAlgSpecAdjunction R).homEquiv V
    (op (CommAlgCat.of K K[X]))).symm a).unop.hom
  have ha : (algΓAlgSpecAdjunction R).unit.app V ≫
      (algSpec R).map (CommAlgCat.ofHom f).op = a :=
    ((algΓAlgSpecAdjunction R).homEquiv V (op (CommAlgCat.of K K[X]))).apply_symm_apply a
  have hc := commute_specialization p h₂ h₀ hq f (Lie.affinizationFactor Tor s)
  have he := congrArg (fun x => (algΓAlgSpecAdjunction R).unit.app V ≫ x) hc.eq
  simp only [MonObj.comp_mul, Lie.affineMap_apply, ← Category.assoc, ha,
    Lie.unit_affinizationFactor] at he
  exact he

include p in
/-- A based polynomial curve acting trivially on the Lie algebra is constant. -/
private theorem trivial [Infinite K] (h₂ : (2 : K) ≠ 0)
    {q : Lie.AffinePoints G K[X]} (h₀ : Lie.affineMap G (Polynomial.aeval (0 : K)) q = 1)
    (hq : ∀ a : K, adjoint G K (Lie.affineMap G (Polynomial.aeval a) q) = 1) (a : K) :
    Lie.affineMap G (Polynomial.aeval a) q = 1 := by
  obtain ⟨t, rfl⟩ := factor p h₂ h₀ hq
  have h (b : K) : Lie.affineMap G (Polynomial.aeval b) (t ≫ iT) =
      Lie.affineMap Tor (Polynomial.aeval b) t ≫ iT := by
    rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  rw [h, torus_constant p.isSplitTorus t a, ← h, h₀]

end CurveRigidity

/-- The initial value and adjoint action determine a polynomial curve. -/
theorem regularCurveAdRigidity : RegularCurveAdRigidityStatement.{u} := by
  intro K _ _ G _ hG hp f g hf hg h0 had
  let := hG.smooth
  obtain ⟨S, i, hi, hs⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  obtain ⟨p⟩ := splitPinningExistence K G hG S hs i hi
  have h₂ : (2 : K) ≠ 0 := by
    intro he
    have hd := (ringChar.spec K 2).mp (by simpa only [Nat.cast_ofNat] using he)
    exact (not_le.mpr (show 2 < ringChar K by omega)) (Nat.le_of_dvd (by decide) hd)
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  let q := x * y⁻¹
  have he (a : K) : Lie.affineMap G (Polynomial.aeval a) q = f a * (g a)⁻¹ := by
    dsimp only [q]
    rw [map_mul, map_inv, hx, hy]
  have hq : Lie.affineMap G (Polynomial.aeval (0 : K)) q = 1 := by
    rw [he, h0, mul_inv_cancel]
  have hA (a : K) : adjoint G K (Lie.affineMap G (Polynomial.aeval a) q) = 1 := by
    rw [he, map_mul, had, ← map_mul (adjoint G K), mul_inv_cancel, map_one]
  funext a
  exact mul_inv_eq_one.mp ((he a).symm.trans (CurveRigidity.trivial p h₂ hq hA a))

end Langlands.Endoscopy.Weighted.GradedNilpotent
