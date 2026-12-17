import Langlands.Ngo.PrincipalCentralizer
import Langlands.Ngo.PrincipalCentralizerBorelProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Dynamic.OppositeCellContraction
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof

/-! # Contraction of the principal Lie centralizer by the height cocharacter -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Opposite AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem extend_self (x : Additive (lieKernel G k)) :
    lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) x = x := by
  apply Additive.toMul.injective
  exact lieKernelMap_id G x.toMul

private theorem fixes_iff (x : Additive (lieKernel G k)) (g : Lie.AffinePoints G k) :
    g ∈ (Lie.elementCentralizer G x.toMul).carrier _ ↔ adjoint G k g x = x := by
  rw [Lie.mem_elementCentralizer_adjoint_iff, extend_self]
  rfl

/-- Nonzero vectors in the distinct simple root spaces are independent. -/
private theorem pinned_independent : LinearIndependent k p.pinning.rootVector := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let f : p.base.support → characterLattice p.torus := fun a => p.rootDatum.root a.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (p.rootDatum.root.injective h)
  have hi := (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep.comp hf
  exact iSupIndep.linearIndependent _ hi p.pinning.rootVector_mem p.pinning.rootVector_ne_zero

/-- Comparison of the simple coefficients forces each simple root to take value one. -/
private theorem simple_value (t : Lie.AffinePoints p.torus.toGrp k)
    (ht : adjoint G k (t ≫ p.inclusion.hom.hom) (principalPlus p) = principalPlus p)
    (a : p.base.support) :
    characterLattice.pointCharacters p.torus _ t (.ofAdd (p.rootDatum.root a.val)) = 1 := by
  let c : p.base.support → k := fun i => Lie.characterValue (p.rootDatum.root i.val) t
  have hs : (∑ i, c i • p.pinning.rootVector i) =
      ∑ i : p.base.support, (1 : k) • p.pinning.rootVector i := by
    simp only [one_smul]
    change _ = principalPlus p
    rw [← ht, principalPlus, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (mem_weightSpace.mp (p.pinning.rootVector_mem i)) k t
    rw [extend_self] at h
    exact h.symm
  have hc : c a = 1 := Fintype.linearIndependent_iffₛ.mp (pinned_independent p) c (fun _ => 1) hs a
  rw [characterLattice.pointCharacters_apply]
  have ha : Lie.characterValue (p.rootDatum.root a.val) t = 1 := Units.ext hc
  unfold Lie.characterValue at ha
  rw [map_eq_one_iff _ (Gm.affinePointsEquiv _).injective] at ha
  rw [ha, map_one]

/-- The root lattice is spanned over the integers by the simple roots, so the
common simple-root kernel lies in the functorial centre. -/
private theorem center_of_torus_fixes {l : Lie.AffinePoints G k}
    (hl : l ∈ (Dynamic.centralizer p.positiveGm).carrier _)
    (he : adjoint G k l (principalPlus p) = principalPlus p) :
    l ∈ (center G).carrier _ := by
  rw [p.centralizer_positiveGm] at hl
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hl
  refine (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive p.isSplitTorus
    p.isMaximalTorus _ _).2 ⟨t, rfl, ?_⟩
  intro α hα
  rw [← p.isRootDatum.2.1] at hα
  obtain ⟨b, rfl⟩ := hα
  suffices H : ∀ χ ∈ Submodule.span ℤ (p.rootDatum.root '' p.base.support),
      characterLattice.pointCharacters p.torus _ t (.ofAdd χ) = 1 from
    H _ (p.base.root_mem_span_int b)
  intro χ hχ
  induction hχ using Submodule.span_induction with
  | mem χ hχ =>
      obtain ⟨a, ha, rfl⟩ := hχ
      exact simple_value p t he ⟨a, ha⟩
  | zero => exact map_one _
  | add χ ψ _ _ hχ hψ => rw [ofAdd_add, map_mul, hχ, hψ, one_mul]
  | smul n χ _ hχ => rw [ofAdd_zsmul, map_zpow, hχ, one_zpow]

/-- The stabilizer of a weight vector is normalized by the acting torus.
On an affine refinement its inverse action is scalar on the given vector. -/
private theorem normalizes_stabilizer {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) {χ : characterLattice T} {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace i χ) :
    (Lie.elementCentralizer G x.toMul).IsNormalizedBy (SubgroupFunctor.range i) := by
  intro U y g hy hg
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  apply (Lie.mem_elementCentralizer G).mpr
  intro A _ _ b
  have hg' := (Lie.mem_elementCentralizer_adjoint_iff G x.toMul (b ≫ g)).mp
    ((Lie.elementCentralizer G x.toMul).comp_mem b hg)
  have hw := (mem_weightSpace.mp hx) A (b ≫ t)⁻¹
  rw [GrpObj.inv_comp] at hw
  suffices h : b ≫ ((t ≫ i.hom.hom) * g * (t ≫ i.hom.hom)⁻¹) ∈
      (Lie.elementCentralizer G x.toMul).carrier _ by
    simpa only [Category.id_comp] using (Lie.mem_elementCentralizer G).mp h A (𝟙 _)
  rw [Lie.mem_elementCentralizer_adjoint_iff]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, map_mul, Module.End.mul_apply]
  erw [hw, map_smul, hg', ← hw, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Module.End.one_apply]

private theorem positive_normalizes :
    (Lie.elementCentralizer G (principalPlus p).toMul).IsNormalizedBy
      (SubgroupFunctor.range p.positiveGm) := by
  have h := principalPlus_mem_principalGrade p
  rw [principalGrade_eq_weightSpace_positiveGm] at h
  exact normalizes_stabilizer p.positiveGm h

section Evaluation

local notation "R" => CommRingCat.of k
set_option quotPrecheck false in
local notation "U" => (algSpec R).obj (op (CommAlgCat.of R k))
set_option quotPrecheck false in
local notation "P" => (algSpec R).obj (op (CommAlgCat.of R (Polynomial k)))

/-- Pulling back along the point with coordinate `X` and then evaluating
amounts to restricting to the section with the specified coordinate. -/
private theorem polynomial_sections :
    ∃ q : P ⟶ U ⊗ AffineLine.scheme (Spec R),
      ∀ (a : k) (s : U ⟶ AffineLine.scheme (Spec R)),
      AffineLine.homEquiv U s = (Scheme.ΓSpecIso R).inv a →
      (algSpec R).map (CommAlgCat.ofHom (Polynomial.aeval a)).op ≫ q = lift (𝟙 U) s := by
  let b : P ⟶ U := (algSpec R).map (CommAlgCat.ofHom (Algebra.ofId R (Polynomial k))).op
  let X : P ⟶ AffineLine.scheme (Spec R) := (AffineLine.homEquiv P).symm
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)
  refine ⟨lift b X, fun a s hs => ?_⟩
  rw [comp_lift]
  congr 1
  · have hb : (CommAlgCat.ofHom (Algebra.ofId R (Polynomial k))) ≫
        CommAlgCat.ofHom (Polynomial.aeval a) = 𝟙 (CommAlgCat.of R k) := by
      ext
    dsimp only [b]
    rw [← Functor.map_comp, ← op_comp, hb, op_id, CategoryTheory.Functor.map_id]
  · apply AffineLine.hom_ext
    dsimp only [X]
    rw [AffineLine.homEquiv_comp, Equiv.apply_symm_apply, hs]
    change (Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    simp

end Evaluation

/-- On the parabolic, the cocharacter orbit of a point fixing the pinned sum
extends in the same stabilizer and ends at a central point. -/
private theorem pinned_path (g : Lie.AffinePoints G k)
    (hg : adjoint G k g (principalPlus p) = principalPlus p)
    (hP : g ∈ (Dynamic.parabolic p.positiveGm).carrier _) :
    ∃ path : Lie.AffinePoints G (Polynomial k),
      path ∈ (Lie.elementCentralizer G (principalPlus p).toMul).carrier _ ∧
      Lie.affineMap G (Polynomial.aeval (1 : k)) path = g ∧
      Lie.affineMap G (Polynomial.aeval (0 : k)) path ∈ (center G).carrier _ := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let F := Lie.elementCentralizer G (principalPlus p).toMul
  obtain ⟨H, j, hj, hjc⟩ := Lie.elementCentralizer_isClosedRepresentable G (principalPlus p).toMul
  obtain ⟨e, he⟩ := (Dynamic.mem_parabolic p.positiveGm).mp hP
  have heF : e ∈ F.carrier _ := by
    obtain ⟨e', he'⟩ := hj.exists_lift_of_isOrbitExtension hjc p.positiveGm
      (positive_normalizes p) ((fixes_iff _ _).mpr hg) he
    rw [show F = SubgroupFunctor.range j from hj.2.symm]
    exact SubgroupFunctor.mem_range.mpr ⟨e', he'⟩
  have hl : Dynamic.HasLimit p.positiveGm g (Dynamic.evalZero e) := ⟨e, he, rfl⟩
  have h0 : Dynamic.evalZero e ∈ (center G).carrier _ := by
    apply center_of_torus_fixes p (hl.mem_centralizer p.positiveGm)
    apply (fixes_iff _ _).mp
    exact F.comp_mem _ heF
  obtain ⟨q, hq⟩ := polynomial_sections (k := k)
  refine ⟨q ≫ e, F.comp_mem q heF, ?_, ?_⟩
  · rw [Lie.affineMap_apply, ← Category.assoc, hq 1 (1 ≫ AffineLine.unitInclusion _)
        (by rw [AffineLine.homEquiv_comp_unitInclusion, map_one, map_one]; rfl)]
    exact Dynamic.IsOrbitExtension.evalOne p.positiveGm he
  · rw [Lie.affineMap_apply, ← Category.assoc, hq 0 (toUnit _ ≫ AffineLine.zeroSection _)
        (by rw [AffineLine.homEquiv_comp_zeroSection, map_zero])]
    exact h0

/-- Conjugation by a constant point transports centralizer membership even
on a polynomial test. -/
private theorem conjugate_mem {A : Type u} [CommRing A] [Algebra k A]
    (v : Lie.AffinePoints G k) (x : Additive (lieKernel G k)) (g : Lie.AffinePoints G A)
    (hg : g ∈ (Lie.elementCentralizer G x.toMul).carrier _) :
    let w := Lie.affineMap G (Algebra.ofId k A) v
    w * g * w⁻¹ ∈ (Lie.elementCentralizer G (adjoint G k v x).toMul).carrier _ := by
  let w := Lie.affineMap G (Algebra.ofId k A) v
  let z := lieKernelMapLinear G (Algebra.ofId k A) x
  have hfix : adjoint G A g z = z := (Lie.mem_elementCentralizer_adjoint_iff G x.toMul g).mp hg
  have hcancel : adjoint G A w⁻¹ (adjoint G A w z) = z := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  apply (Lie.mem_elementCentralizer_adjoint_iff G _ _).mpr
  change adjoint G A (w * g * w⁻¹) (lieKernelMapLinear G (Algebra.ofId k A) (adjoint G k v x)) =
    lieKernelMapLinear G (Algebra.ofId k A) (adjoint G k v x)
  rw [adjoint_naturality, map_mul, Module.End.mul_apply, hcancel, map_mul,
    Module.End.mul_apply, hfix]

omit [IsAffineHom G.X.hom] in
private theorem eval_constant (v : Lie.AffinePoints G k) (a : k) :
    Lie.affineMap G (Polynomial.aeval a) (Lie.affineMap G (Algebra.ofId k (Polynomial k)) v) = v := by
  rw [← Lie.affineMap_comp, Subsingleton.elim ((Polynomial.aeval a).comp
    (Algebra.ofId k (Polynomial k))) (AlgHom.id k k), Lie.affineMap_id]

/-- Conjugate to the pinned case, contract there and conjugate the path back. -/
theorem principalCentralizerContraction :
    PrincipalCentralizerContractionStatement.{u} := by
  intro k _ _ G _ p hgood v x g hg
  have hfix : adjoint G k (v⁻¹ * g * v) (principalPlus p) = principalPlus p := by
    have hx := (fixes_iff x g).mp hg
    dsimp only [x] at hx
    rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, hx,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  obtain ⟨f, hf, h1, h0⟩ := pinned_path p _ hfix (principalCentralizerBorel k G p hgood _ hfix)
  let w := Lie.affineMap G (Algebra.ofId k (Polynomial k)) v
  refine ⟨w * f * w⁻¹, conjugate_mem v (principalPlus p) f hf, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, h1, show Lie.affineMap G (Polynomial.aeval (1 : k)) w = v
        from eval_constant v 1]
    group
  · rw [map_mul, map_mul, map_inv, ← (commute_of_mem_center h0 _).eq, mul_inv_cancel_right]
    exact h0

end Langlands.Ngo
