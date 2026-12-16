import Langlands.Ngo.PrincipalCentralizerBorel
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Absolute.BruhatCoveringProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.WeightExclusion
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity
import Langlands.GroupScheme.Rational.PositiveRootStabilizerAveraging

/-! # The stabilizer of the pinned sum belongs to the positive Borel -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
namespace PrincipalCentralizerBorel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

section Tangent

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Conjugation by a point of a subgroup preserves its tangent submodule. -/
private theorem adjoint_mem (F : SubgroupFunctor G) {g : Lie.AffinePoints G A}
    (hg : g ∈ F.carrier _) {x : Additive (lieKernel G A)} (hx : x ∈ F.lie A) :
    adjoint G A g x ∈ F.lie A := by
  have hc : Lie.constant G g ∈ F.carrier _ := F.comp_mem _ hg
  exact (F.carrier _).mul_mem ((F.carrier _).mul_mem hc hx) ((F.carrier _).inv_mem hc)

/-- For a closed subgroup we can test tangent membership after an injective
map of coefficient rings, even in the presence of nilpotents. -/
private theorem reflect_lie {H : GroupScheme (Spec (CommRingCat.of k))}
    (i : H ⟶ G) (hi : IsClosedSubgroup i) (f : A →ₐ[k] B) (hf : Function.Injective f)
    {x : Additive (lieKernel G A)}
    (hx : lieKernelMapLinear G f x ∈ (SubgroupFunctor.range i).lie B) :
    x ∈ (SubgroupFunctor.range i).lie A := by
  let d := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) f
  let j := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom d).op
  have hd : Function.Injective d := by
    intro a b h
    exact TrivSqZeroExt.ext (hf (congrArg TrivSqZeroExt.fst h)) (hf (congrArg TrivSqZeroExt.snd h))
  have : IsSchemeTheoreticallyDominant j.left :=
    isSchemeTheoreticallyDominant_specMap (φ := CommRingCat.ofHom d.toRingHom) hd
  have : IsClosedImmersion i.hom.hom.left := hi
  change j ≫ x.toMul.val ∈ (SubgroupFunctor.range i).carrier _ at hx
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hx
  obtain ⟨z, hz⟩ := exists_lift_of_isSchemeTheoreticallyDominant i.hom.hom.left
    x.toMul.val.left j.left y.left (congrArg Over.Hom.left hy)
  refine SubgroupFunctor.mem_range.mpr ⟨Over.homMk z ?_, Over.OverMorphism.ext hz⟩
  rw [← Over.w i.hom.hom, ← Category.assoc, hz, Over.w]

private theorem map_const (f : A →ₐ[k] B) (x : Additive (lieKernel G k)) :
    lieKernelMapLinear G f (lieKernelMapLinear G (Algebra.ofId k A) x) =
      lieKernelMapLinear G (Algebra.ofId k B) x := by
  apply Additive.toMul.injective
  rw [lieKernelMapLinear_toMul, lieKernelMapLinear_toMul, ← lieKernelMap_comp,
    lieKernelMapLinear_toMul]
  rw [show f.comp (Algebra.ofId k A) = Algebra.ofId k B by ext]

end Tangent

section Orbit

local notation:max "test" A:max => Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of (CommRingCat.of k) A))
local notation:max "pull" f:max => CategoryTheory.Functor.map (algSpec (CommRingCat.of k)) (Quiver.Hom.op (CommAlgCat.ofHom f))

/-- Polynomial and Laurent descriptions of a parabolic orbit, with the
zero specialization in the dynamic centralizer. -/
private theorem polynomial_orbit (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {b : Lie.AffinePoints G k} (hb : b ∈ (Dynamic.parabolic χ).carrier _) :
    ∃ (q : Lie.AffinePoints G (Polynomial k))
      (s : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp (LaurentPolynomial k)),
      Lie.affineMap G (Polynomial.aeval (0 : k)) q ∈ (Dynamic.centralizer χ).carrier _ ∧
      Lie.affineMap G Polynomial.toLaurentAlg q =
        (s ≫ χ.hom.hom) * Lie.affineMap G (Algebra.ofId k (LaurentPolynomial k)) b *
          (s ≫ χ.hom.hom)⁻¹ := by
  obtain ⟨e, he⟩ := Dynamic.mem_parabolic χ |>.mp hb
  let S := Spec (CommRingCat.of k)
  let P := Polynomial k
  let L := LaurentPolynomial k
  let a : test P ⟶ test k := pull (Algebra.ofId k P)
  let x : test P ⟶ AffineLine.scheme S :=
    (AffineLine.homEquiv _).symm ((Scheme.ΓSpecIso (CommRingCat.of P)).inv Polynomial.X)
  let z : test k ⟶ test P := pull (Polynomial.aeval (0 : k))
  let j : test L ⟶ test P := pull (Polynomial.toLaurentAlg (R := k))
  let t : Lˣ := (LaurentPolynomial.isUnit_T (R := k) 1).unit
  let s : test L ⟶ (Gm S).X := (Gm.pointsEquiv _ _).symm
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.toMonoidHom t)
  refine ⟨lift a x ≫ e, s, ?_, ?_⟩
  · have hza : z ≫ a = 𝟙 _ := by
      dsimp only [z, a]
      rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
      have h : (Polynomial.aeval (0 : k)).comp (Algebra.ofId k P) = AlgHom.id k k := by ext
      rw [h, CommAlgCat.ofHom_id, op_id, CategoryTheory.Functor.map_id]
    have hzx : z ≫ x = toUnit _ ≫ AffineLine.zeroSection S := by
      apply AffineLine.hom_ext
      dsimp only [x]
      rw [AffineLine.homEquiv_comp_zeroSection, AffineLine.homEquiv_comp, Equiv.apply_symm_apply]
      change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : k)).toRingHom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of P)).inv Polynomial.X) = 0
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      simp
      exact Polynomial.eval_X
    change z ≫ lift a x ≫ e ∈ _
    rw [← Category.assoc, comp_lift, hza, hzx]
    exact Dynamic.HasLimit.mem_centralizer χ (g := b) ⟨e, he, rfl⟩
  · have hja : j ≫ a = pull (Algebra.ofId k L) := by
      dsimp only [j, a]
      rw [← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
      rw [show (Polynomial.toLaurentAlg (R := k)).comp (Algebra.ofId k P) =
        Algebra.ofId k L by ext]
    have hjx : j ≫ x = s ≫ AffineLine.unitInclusion S := by
      apply AffineLine.hom_ext
      dsimp only [x, s]
      rw [AffineLine.homEquiv_comp_unitInclusion, AffineLine.homEquiv_comp,
        Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      change (Spec.map (CommRingCat.ofHom (Polynomial.toLaurentAlg (R := k)).toRingHom)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of P)).inv Polynomial.X) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).inv (LaurentPolynomial.T 1)
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      exact congrArg (Scheme.ΓSpecIso (CommRingCat.of L)).inv (Polynomial.toLaurent_X (R := k))
    change j ≫ lift a x ≫ e = _
    rw [← Category.assoc, comp_lift, hja, hjx, ← lift_whiskerLeft, Category.assoc, he]
    simp only [Dynamic.orbit, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, lift_snd]
    rw [lift_fst]
    rfl

/-- A parabolic tangent condition on a polynomial family can be checked on
its restriction to the multiplicative group before evaluating at zero. -/
private theorem specialize (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (q : Lie.AffinePoints G (Polynomial k)) (x : Additive (lieKernel G k))
    (h : adjoint G (LaurentPolynomial k) (Lie.affineMap G Polynomial.toLaurentAlg q)
      (lieKernelMapLinear G (Algebra.ofId k (LaurentPolynomial k)) x) ∈
        (Dynamic.parabolic χ).lie _) :
    adjoint G k (Lie.affineMap G (Polynomial.aeval (0 : k)) q) x ∈
      (Dynamic.parabolic χ).lie k := by
  have hr := (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2
  have hp : adjoint G (Polynomial k) q (lieKernelMapLinear G (Algebra.ofId k (Polynomial k)) x) ∈
      (Dynamic.parabolic χ).lie _ := by
    rw [← hr]
    apply reflect_lie _ (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)
      Polynomial.toLaurentAlg Polynomial.toLaurent_injective
    rw [hr, adjoint_naturality, map_const]
    exact h
  have hz := (Dynamic.parabolic χ).lie_map_mem _ (Polynomial.aeval (0 : k)) hp
  rw [adjoint_naturality, map_const, TorusConjugation.lieKernelMapLinear_ofId_self] at hz
  exact hz

variable (p : SplitPinning G)

private theorem positive_weight : principalPlus p ∈ weightSpace p.positiveGm
    (Gm.powerHom _ p.positiveScale) := by
  have h := principalPlus_mem_principalGrade p
  rw [principalGrade_eq_weightSpace_positiveGm, mul_one] at h
  exact h

private theorem torus_le : SubgroupFunctor.range p.inclusion ≤ Dynamic.parabolic p.positiveGm := by
  rw [← p.centralizer_positiveGm]
  exact Dynamic.centralizer_le_parabolic _

private theorem conj_torus (n : normalizerPoints p.inclusion)
    {U : Over (Spec (CommRingCat.of k))} {t : U ⟶ G.X}
    (ht : t ∈ (SubgroupFunctor.range p.inclusion).carrier _) :
    G.constantPoint n.val U * t * (G.constantPoint n.val U)⁻¹ ∈
      (Dynamic.parabolic p.positiveGm).carrier U :=
  torus_le p _ (SubgroupFunctor.conj_mem_of_mem_normalizer
    (F := SubgroupFunctor.range p.inclusion) (normalizerPointsRestrict p.inclusion _ n).property ht)

/-- Conjugating the right factor along the grading preserves the tangent
condition, since the principal sum is a single weight for this grading. -/
private theorem orbit_mem (n : normalizerPoints p.inclusion)
    {A : Type u} [CommRing A] [Algebra k A]
    (b : Lie.AffinePoints G A) (s : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A)
    (h : adjoint G A (G.constantPoint n.val (test A) * b)
      (lieKernelMapLinear G (Algebra.ofId k A) (principalPlus p)) ∈
        (Dynamic.parabolic p.positiveGm).lie A) :
    adjoint G A (G.constantPoint n.val (test A) *
      ((s ≫ p.positiveGm.hom.hom) * b * (s ≫ p.positiveGm.hom.hom)⁻¹))
        (lieKernelMapLinear G (Algebra.ofId k A) (principalPlus p)) ∈
          (Dynamic.parabolic p.positiveGm).lie A := by
  let t := s ≫ p.positiveGm.hom.hom
  let m := G.constantPoint n.val (test A)
  have ht : t ∈ (SubgroupFunctor.range p.inclusion).carrier _ := by
    apply SubgroupFunctor.mem_range.mpr
    refine ⟨s ≫ (CommGroupScheme.groupHom p.positiveCocharacter).hom.hom, ?_⟩
    rw [Category.assoc]
    rfl
  have hw := mem_weightSpace.mp (positive_weight p) A s⁻¹
  rw [GrpObj.inv_comp] at hw
  rw [show m * (t * b * t⁻¹) = (m * t * m⁻¹) * ((m * b) * t⁻¹) by group,
    map_mul, Module.End.mul_apply]
  apply adjoint_mem _ (conj_torus p n ht)
  rw [map_mul, Module.End.mul_apply, hw, map_smul]
  exact Submodule.smul_mem _ _ h

/-- In the Bruhat decomposition we can remove the right parabolic factor
by specializing its orbit to a torus point. -/
private theorem remove_right (n : normalizerPoints p.inclusion) {b : Lie.AffinePoints G k}
    (hb : b ∈ (Dynamic.parabolic p.positiveGm).carrier _)
    (h : adjoint G k (G.constantPoint n.val (test k) * b) (principalPlus p) ∈
      (Dynamic.parabolic p.positiveGm).lie k) :
    basePointAdjoint n.val (principalPlus p) ∈ (Dynamic.parabolic p.positiveGm).lie k := by
  obtain ⟨q, s, hz, hj⟩ := polynomial_orbit p.positiveGm hb
  let P := Dynamic.parabolic p.positiveGm
  let m := G.constantPoint n.val (test k)
  let l := Lie.affineMap G (Polynomial.aeval (0 : k)) q
  have hl : l ∈ (SubgroupFunctor.range p.inclusion).carrier _ := by
    rw [← p.centralizer_positiveGm]
    exact hz
  have hml : adjoint G k (m * l) (principalPlus p) ∈ P.lie k := by
    have hs := specialize p.positiveGm (G.constantPoint n.val (test (Polynomial k)) * q)
      (principalPlus p)
    simp only [map_mul (Lie.affineMap G _), hj, Lie.affineMap_apply, constantPoint_naturality] at hs
    apply hs
    apply orbit_mem p n _ s
    have hL := P.lie_map_mem _ (Algebra.ofId k (LaurentPolynomial k)) h
    rw [adjoint_naturality, map_mul, Lie.affineMap_apply, constantPoint_naturality] at hL
    exact hL
  have hc := adjoint_mem P ((P.carrier _).inv_mem (conj_torus p n hl)) hml
  rw [← Module.End.mul_apply, ← map_mul, show (m * l * m⁻¹)⁻¹ * (m * l) = m by group] at hc
  exact hc

end Orbit

section Weyl

variable (p : SplitPinning G) (n : normalizerPoints p.inclusion)

local instance : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1

/-- Each simple-root summand has a nonzero image in a distinct weight
space. Membership in the parabolic tangent space excludes negative weights. -/
private theorem simple_nonnegative
    (h : basePointAdjoint n.val (principalPlus p) ∈ (Dynamic.parabolic p.positiveGm).lie k)
    (a : p.base.support) :
    0 ≤ latticePairing p.torus (weylAction p.inclusion n (p.rootDatum.root a.val))
      p.positiveCocharacter := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let χ (b : p.base.support) := weylAction p.inclusion n (p.rootDatum.root b.val)
  have hw (b : p.base.support) : basePointAdjoint n.val (p.pinning.rootVector b) ∈
      weightSpace p.inclusion (χ b) := by
    dsimp only [χ]
    rw [← map_weightSpace_weylAction]
    exact ⟨_, p.pinning.rootVector_mem b, rfl⟩
  have hi := isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus p.inclusion
  let π := weightComponentProjection (weightSpace p.inclusion) hi (χ a)
  have hπ : π (basePointAdjoint n.val (principalPlus p)) =
      basePointAdjoint n.val (p.pinning.rootVector a) := by
    rw [principalPlus, map_sum, map_sum, Finset.sum_eq_single a]
    · exact weightComponentProjection_of_mem _ hi _ (hw a)
    · intro b _ hba
      apply weightComponentProjection_of_mem_ne _ hi _ (hw b)
      exact fun e => hba (Subtype.ext (p.rootDatum.root.injective
        ((weylAction p.inclusion n).injective e)))
    · simp
  by_contra hn
  have hk : nonnegativeWeightSpan p.inclusion p.positiveCocharacter ≤ LinearMap.ker π := by
    refine iSup₂_le fun ψ hψ y hy => LinearMap.mem_ker.mpr ?_
    apply weightComponentProjection_of_mem_ne _ hi _ hy
    intro e
    rw [e] at hψ
    exact hn hψ
  have hm := (mem_nonnegativeWeightSpan_iff_mem_parabolic p.isSplitTorus p.inclusion
    p.positiveCocharacter _).mpr h
  have hz := LinearMap.mem_ker.mp (hk hm)
  rw [hπ] at hz
  apply p.pinning.rootVector_ne_zero a
  have hy := congrArg (basePointAdjoint n.val⁻¹) hz
  rw [← Module.End.mul_apply, basePointAdjoint_inv_mul, Module.End.one_apply, map_zero] at hy
  exact hy

/-- Nonnegative values on the simple roots determine the signs on all
roots for any regular linear functional. -/
private theorem sign_iff (f : characterLattice p.torus →ₗ[ℤ] ℤ)
    (hf : ∀ a : p.base.support, 0 ≤ f (p.rootDatum.root a.val))
    (a : p.rootIndex) (ha : f (p.rootDatum.root a) ≠ 0) :
    0 < f (p.rootDatum.root a) ↔
      0 < latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter := by
  let d := (latticePairing p.torus).flip p.positiveCocharacter
  have hd (j : p.base.support) : 0 ≤ d (p.rootDatum.root j.val) :=
    ((p.latticePairing_root_positiveCocharacter_pos_iff j.val).mpr
      (p.base.isPos_of_mem_support j.property)).le
  change _ ↔ 0 < d (p.rootDatum.root a)
  have hda : d (p.rootDatum.root a) ≠ 0 := p.latticePairing_root_positiveCocharacter_ne_zero a
  obtain ⟨c, _, hc⟩ := p.base.exists_root_eq_sum_nat_or_neg a
  have hsum (g : characterLattice p.torus →ₗ[ℤ] ℤ)
      (hg : ∀ j : p.base.support, 0 ≤ g (p.rootDatum.root j.val)) :
      0 ≤ g (∑ j ∈ p.base.support, c j • p.rootDatum.root j) := by
    rw [map_sum]
    apply Finset.sum_nonneg
    intro j hj
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (hg ⟨j, hj⟩)
  rcases hc with hc | hc
  · rw [hc] at ha hda ⊢
    exact iff_of_true (lt_of_le_of_ne (hsum f hf) ha.symm) (lt_of_le_of_ne (hsum d hd) hda.symm)
  · rw [hc, map_neg, map_neg]
    exact iff_of_false (not_lt_of_ge (neg_nonpos.mpr (hsum f hf)))
      (not_lt_of_ge (neg_nonpos.mpr (hsum d hd)))

private theorem normalizer_mem
    (h : basePointAdjoint n.val (principalPlus p) ∈ (Dynamic.parabolic p.positiveGm).lie k) :
    n.val ∈ (Dynamic.parabolic p.positiveGm).carrier _ := by
  have hw : (QuotientGroup.mk n : relativeWeylGroup p.inclusion) = 1 := by
    apply hasTrivialPositiveRootStabilizer p.inclusion p.isConnectedReductive
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
      p.isGenericCocharacter_positiveCocharacter
    intro α hα
    rw [relativeWeylCharacterAction_mk]
    have hn := p.isGenericCocharacter_positiveCocharacter _
      ((weylAction_mem_roots_iff n α).mpr hα)
    obtain ⟨a, rfl⟩ : ∃ a, p.rootDatum.root a = α := by
      rw [← Set.mem_range, p.isRootDatum.2.1]
      exact hα
    exact sign_iff p (((latticePairing p.torus).flip p.positiveCocharacter).comp
      (weylAction p.inclusion n).toLinearMap) (simple_nonnegative p n h) a hn
  have hc := (QuotientGroup.eq_one_iff n).mp hw
  rw [Subgroup.mem_subgroupOf] at hc
  have ht := centralizerPoints_le_torusCentralizer p.inclusion hc
  rw [maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus] at ht
  exact torus_le p _ ht

end Weyl

variable (p : SplitPinning G)

private theorem in_parabolic_lie :
    principalPlus p ∈ (Dynamic.parabolic p.positiveGm).lie k := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  apply (dynamicLie k G p.positiveGm (principalPlus p).toMul).2.1.mpr
  refine (le_iSup (fun n : ℕ => weightSpace p.positiveGm (Gm.powerHom _ n))
    p.positiveScale.toNat) ?_
  rw [Int.toNat_of_nonneg p.positiveScale_pos.le]
  exact positive_weight p

private theorem borel_pair :
    IsBorelPair (Dynamic.Affine.parabolicHom p.positiveGm) p.inclusion := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have hP := Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm
  have hZ : (Dynamic.centralizer p.positiveGm).IsRepresentedBy p.inclusion :=
    ⟨Over.mono_of_mono_left _, p.centralizer_positiveGm.symm⟩
  refine ⟨?_, p.isMaximalTorus, Dynamic.centralizerToParabolic hP hZ,
    Dynamic.centralizerToParabolic_comp hP hZ⟩
  exact (regularCocharacterBorel k G p.isConnectedReductive p.torus p.inclusion p.isSplitTorus
    p.isMaximalTorus).1 p.positiveCocharacter p.isGenericCocharacter_positiveCocharacter _ _
      (Dynamic.Affine.isClosedSubgroup_parabolicHom _) hP

private theorem decompose [IsAlgClosed k] (g : Lie.AffinePoints G k) :
    ∃ (b₁ b₂ : Lie.AffinePoints G k) (n : normalizerPoints p.inclusion),
      b₁ ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
      b₂ ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
      g = b₁ * (G.constantPoint n.val (TorusConjugation.baseTest k) * b₂) := by
  let i := Dynamic.Affine.parabolicHom p.positiveGm
  obtain ⟨x, y, n, hg⟩ := absoluteBruhatCovering k G p.isConnectedReductive _ p.torus i
    p.inclusion (borel_pair p) (TorusConjugation.basePoint g)
  have hm (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (Dynamic.Affine.parabolicScheme p.positiveGm).X) :
      G.constantPoint (a ≫ i.hom.hom) (TorusConjugation.baseTest k) ∈
        (Dynamic.parabolic p.positiveGm).carrier _ := by
    rw [← (Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm).2]
    exact (SubgroupFunctor.range i).comp_mem _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)
  refine ⟨_, _, n, hm x, hm y, ?_⟩
  rw [← TorusConjugation.constantPoint_basePoint g, hg, constantPoint_mul,
    constantPoint_mul, mul_assoc]

private theorem containment [IsAlgClosed k] (g : Lie.AffinePoints G k)
    (hg : adjoint G k g (principalPlus p) = principalPlus p) :
    g ∈ (Dynamic.parabolic p.positiveGm).carrier _ := by
  let P := Dynamic.parabolic p.positiveGm
  obtain ⟨b₁, b₂, n, h₁, h₂, hd⟩ := decompose p g
  let m := G.constantPoint n.val (TorusConjugation.baseTest k)
  have hm : adjoint G k (m * b₂) (principalPlus p) ∈ P.lie k := by
    have he : adjoint G k g (principalPlus p) ∈ P.lie k := hg.symm ▸ in_parabolic_lie p
    have hl := adjoint_mem P ((P.carrier _).inv_mem h₁) he
    rw [← Module.End.mul_apply, ← map_mul, hd, inv_mul_cancel_left] at hl
    exact hl
  have hn := normalizer_mem p n (remove_right p n h₂ hm)
  rw [hd]
  exact (P.carrier _).mul_mem h₁ ((P.carrier _).mul_mem (P.comp_mem _ hn) h₂)

end PrincipalCentralizerBorel

/-- Every rational point stabilizing the pinned principal sum lies in the positive Borel. -/
theorem principalCentralizerBorel : PrincipalCentralizerBorelStatement.{u} := by
  intro k _ _ G _ p _ g hg
  exact PrincipalCentralizerBorel.containment p g hg

end Langlands.Ngo
