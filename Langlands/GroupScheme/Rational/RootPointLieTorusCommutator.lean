import Langlands.GroupScheme.Rational.RootQuotientLieEquiv
import Langlands.GroupScheme.Torus.FiniteMatrixRowWeightCocharacter
import Langlands.GroupScheme.SubgroupFunctor.FpqcMembership
import Mathlib.RingTheory.AdjoinRoot

/-! # The torus commutator characterization of root-point Lie vectors -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.RelativeRoot

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G U : GroupScheme (Spec (CommRingCat.of k))}

/-- A tangent vector gives the infinitesimal torus commutator of a rational point modulo `N`
if their images agree modulo `N` on every test where the character has value `1 + ε`. -/
def IsTorusCommutatorTangent (i : S.toGrp ⟶ G) (a : characterLattice S)
    (N : SubgroupFunctor G) (v : rationalPoints G) (X : Additive (lieKernel G k)) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] (f : DualNumber k →ₐ[k] A)
    (t : Lie.AffinePoints S.toGrp A),
    (Lie.characterValue a t : A) = f (1 + TrivSqZeroExt.inr (1 : k)) →
    let vA := Lie.affineMap G (Algebra.ofId k A)
      (GaloisPointComparison.rationalCoeffEquiv k G v)
    (Lie.affineMap G f X.toMul.val)⁻¹ *
      ((t ≫ i.hom.hom) * vA * (t ≫ i.hom.hom)⁻¹ * vA⁻¹) ∈
      N.carrier ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))

variable [IsAffineHom U.X.hom] in
/-- In a vector group on which the torus acts by one character, the infinitesimal commutator
has coordinates `ε` times the coordinates of the original point. -/
theorem vectorPointLieEquiv_affineMap_eq_action_mul_inv
    {n : ℕ} {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    {b : AutomorphicAction S.toGrp U} {a : characterLattice S}
    (he : IsWeightVectorCoordinates b a e)
    {A : Type u} [CommRing A] [Algebra k A] (f : DualNumber k →ₐ[k] A)
    (t : Lie.AffinePoints S.toGrp A)
    (ht : (Lie.characterValue a t : A) = f (1 + TrivSqZeroExt.inr (1 : k)))
    (v : Lie.AffinePoints U k) :
    Lie.affineMap U f (vectorPointLieEquiv e he.1 (CommAlgCat.of k k)
      (Additive.ofMul v)).toMul.val =
      b.act t (Lie.affineMap U (Algebra.ofId k A) v) *
        (Lie.affineMap U (Algebra.ofId k A) v)⁻¹ := by
  let vA := Lie.affineMap U (Algebra.ofId k A) v
  have hact :
      vectorAffineCoordinates e A (b.act t vA) =
        Multiplicative.ofAdd ((Lie.characterValue a t : A) •
          (vectorAffineCoordinates e A vA).toAdd) := by
    apply Multiplicative.toAdd.injective
    funext j
    have hj := congrFun (he.2 _ t vA) j
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((e _ (b.act t vA)).toAdd j) = _
    rw [hj, Pi.smul_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of A)).hom (_ * _) = _
    rw [(Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.map_mul]
    rfl
  apply (vectorAffineCoordinates e A).injective
  apply Multiplicative.toAdd.injective
  change (vectorAffineCoordinates e A (Lie.affineMap U f
      (vectorLiePoint e he.1 (vectorAffineCoordinates e k v).toAdd).val)).toAdd =
    (vectorAffineCoordinates e A (b.act t vA * vA⁻¹)).toAdd
  rw [he.1.vectorAffineCoordinates_naturality, vectorAffineCoordinates_vectorLiePoint,
    map_mul, map_inv, hact, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  have hvA := he.1.vectorAffineCoordinates_naturality (Algebra.ofId k A) v
  change (vectorAffineCoordinates e A vA).toAdd = _ at hvA
  rw [hvA]
  funext j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ht, map_add, map_one]
  let c := (vectorAffineCoordinates e k v).toAdd j
  change f (TrivSqZeroExt.inr c) =
    (1 + f (TrivSqZeroExt.inr (1 : k))) * (Algebra.ofId k A) c + -(Algebra.ofId k A) c
  have hc : f (TrivSqZeroExt.inl c) = (Algebra.ofId k A) c := f.commutes c
  rw [← hc]
  calc
    f (TrivSqZeroExt.inr c) = f (TrivSqZeroExt.inr (1 : k) * TrivSqZeroExt.inl c) := by
      rw [TrivSqZeroExt.inr_mul_inl]
      simp
    _ = _ := by rw [map_mul]; ring

section Represented

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- The point-to-Lie comparison for a root without higher multiples computes its
infinitesimal torus commutator on every test algebra. -/
theorem rootPointLieEquiv_isTorusCommutatorTangent
    (hS : IsSplitTorus S.toGrp) (i : S.toGrp ⟶ G)
    {a : characterLattice S} (ha : a ≠ 0) (hhigh : HasNoHigherRoots i a)
    (v : (subgroup i a).carrier (Over.mk (𝟙 _))) :
    IsTorusCommutatorTangent i a ⊥ v.val
      (rootPointLieEquiv hS i ha hhigh (Additive.ofMul v)) := by
  obtain ⟨U, hU, j, hj, hcompare⟩ := rootPointLieEquiv_exists_representative hS i ha hhigh
  let : IsAffineHom U.X.hom := hU
  obtain ⟨p, rfl⟩ := (hj.pointsEquiv _).surjective v
  rw [hcompare, representedRootPointLieEquiv_apply]
  intro A _ _ f t ht
  let c := weightVectorCoordinatesOfNoHigherRoots hS i ha hhigh hj
  let pK := GaloisPointComparison.rationalCoeffEquiv k U p
  let pA := Lie.affineMap U (Algebra.ofId k A) pK
  have hr : Lie.affineMap G (Algebra.ofId k A)
      (GaloisPointComparison.rationalCoeffEquiv k G (hj.pointsEquiv _ p).val) =
      pA ≫ j.hom.hom := by
    rw [SubgroupFunctor.IsRepresentedBy.pointsEquiv_apply_coe,
      ← rationalPoints.map_apply, GaloisPointComparison.rationalCoeffEquiv_map,
      affinePointsTarget_apply]
    simp only [pA, pK, Lie.affineMap_apply, Category.assoc]
  have hc := congrArg (fun z : Lie.AffinePoints U A => z ≫ j.hom.hom)
    (vectorPointLieEquiv_affineMap_eq_action_mul_inv c.2.property f t ht pK)
  change Lie.affineMap U f (vectorPointLieEquiv c.2.val c.2.property.1 (CommAlgCat.of k k)
      (Additive.ofMul pK)).toMul.val ≫ j.hom.hom =
    ((subgroupAction i a j hj).act t pA * pA⁻¹) ≫ j.hom.hom at hc
  rw [MonObj.mul_comp, GrpObj.inv_comp, subgroupAction_act_comp] at hc
  dsimp only
  rw [hr]
  have hl : Lie.affineMap G f
      (Lie.targetMapLinear j k
        (vectorPointLieEquiv c.2.val c.2.property.1 (CommAlgCat.of k k)
          (Additive.ofMul pK))).toMul.val =
      (t ≫ i.hom.hom) * (pA ≫ j.hom.hom) * (t ≫ i.hom.hom)⁻¹ *
        (pA ≫ j.hom.hom)⁻¹ := by
    simpa only [lieKernelHomLinear_val, Lie.affineMap_apply, Category.assoc] using hc
  rw [hl, inv_mul_cancel]
  exact (SubgroupFunctor.carrier (⊥ : SubgroupFunctor G) _).one_mem

namespace DoubleRootCommutatorPairing

variable [IsAffineHom U.X.hom] {U₂ : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {a : characterLattice S}
    {j : U ⟶ G} {hj : (subgroup i a).IsRepresentedBy j}
    {j₂ : U₂ ⟶ G} {hj₂ : (subgroup i (2 • a)).IsRepresentedBy j₂}
    (C : DoubleRootCommutatorPairing i a hj hj₂) [IsAffineHom C.V.X.hom]

set_option maxHeartbeats 600000 in
/-- The point-to-Lie comparison through the vector quotient computes the
infinitesimal torus commutator modulo the doubled root subgroup. -/
theorem rootQuotientPointLieEquiv_isTorusCommutatorTangent
    (hS : IsSplitTorus S.toGrp) (ha : a ≠ 0)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a ∉ relativeRoots i) (p : rationalPoints U) :
    IsTorusCommutatorTangent i a (subgroup i (2 • a))
      (rationalPoints.map j p)
      (C.rootQuotientPointLieEquiv hS ha hhigh
        (Additive.ofMul (rationalPoints.map C.q p))) := by
  let X := C.rootQuotientPointLieEquiv hS ha hhigh
    (Additive.ofMul (rationalPoints.map C.q p))
  obtain ⟨Y, hY⟩ := (representedTangentLinearEquiv (subgroup i a) j hj).surjective
    (Submodule.inclusion (weightSpace_le_tangentSubmodule hS i ha) X)
  have hdj : Lie.targetMapLinear j k Y = X := congrArg Subtype.val hY
  have hdq : Lie.targetMapLinear C.q k Y = C.rootQuotientLieEquiv hS ha hhigh X := by
    rw [rootQuotientLieEquiv_apply, C.rootQuotientLieMap_eq_of_sub_mem hS ha X Y]
    rw [hdj, sub_self]
    exact Submodule.zero_mem _
  intro A _ _ f t ht
  let pK := GaloisPointComparison.rationalCoeffEquiv k U p
  let pA := Lie.affineMap U (Algebra.ofId k A) pK
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))
  let d : T ⟶ U.X := (Lie.affineMap U f Y.toMul.val)⁻¹ *
    ((subgroupAction i a j hj).act t pA * pA⁻¹)
  have hmap (D : Type u) [CommRing D] [Algebra k D]
      {H : GroupScheme (Spec (CommRingCat.of k))} (m : U ⟶ H)
      (z : Lie.AffinePoints U D) (g : D →ₐ[k] A) :
      Lie.affineMap H g (z ≫ m.hom.hom) = Lie.affineMap U g z ≫ m.hom.hom := by
    simp only [Lie.affineMap_apply, Category.assoc]
  have hpoint {H : GroupScheme (Spec (CommRingCat.of k))} (m : U ⟶ H) :
      GaloisPointComparison.rationalCoeffEquiv k H (rationalPoints.map m p) =
        pK ≫ m.hom.hom := by
    rw [GaloisPointComparison.rationalCoeffEquiv_map, affinePointsTarget_apply]
  have hd : d ≫ C.q.hom.hom = 1 := by
    change (U.affinePointsTarget C.q _ d) = 1
    have hv := vectorPointLieEquiv_affineMap_eq_action_mul_inv
      C.weightVectorStructure.1.choose_spec.choose_spec f t ht (pK ≫ C.q.hom.hom)
    have hv' : Lie.affineMap C.V f (Lie.targetMapLinear C.q k Y).toMul.val =
        C.action.act t (pA ≫ C.q.hom.hom) * (pA ≫ C.q.hom.hom)⁻¹ := by
      rw [hdq]
      change Lie.affineMap C.V f (C.rootQuotientLieEquiv hS ha hhigh
        ((C.rootQuotientLieEquiv hS ha hhigh).symm _)).toMul.val = _
      rw [LinearEquiv.apply_symm_apply]
      change Lie.affineMap C.V f
        (vectorPointLieEquiv C.weightVectorStructure.1.choose_spec.choose
          C.weightVectorStructure.1.choose_spec.choose_spec.1 (CommAlgCat.of k k)
          (Additive.ofMul (GaloisPointComparison.rationalCoeffEquiv k C.V
            (rationalPoints.map C.q p)))).toMul.val = _
      rw [hpoint, ← hmap]
      exact hv
    dsimp only [d]
    rw [map_mul, map_inv, map_mul, map_inv]
    simp only [affinePointsTarget_apply, ← C.act_comp, ← hmap, ← lieKernelHomLinear_val]
    rw [hv']
    exact inv_mul_cancel _
  have hn : d ∈ ((subgroup i (2 • a)).comap j).carrier T := by
    rw [← C.isFppfQuotient.2.2.2, mem_range_kernelι_iff]
    exact hd
  change d ≫ j.hom.hom ∈ (subgroup i (2 • a)).carrier T at hn
  dsimp only [d] at hn
  rw [MonObj.mul_comp, GrpObj.inv_comp, MonObj.mul_comp, GrpObj.inv_comp,
    subgroupAction_act_comp, ← hmap, ← lieKernelHomLinear_val, hdj] at hn
  dsimp only
  rw [hpoint, hmap]
  simpa only [mul_assoc] using hn

end DoubleRootCommutatorPairing

end Represented

open Polynomial in
/-- A nonzero split-torus character attains `1 + ε` after a finite faithfully flat
extension of the dual numbers. -/
private theorem exists_torusCommutatorTest
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} (ha : a ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (f : DualNumber k →ₐ[k] A)
      (t : Lie.AffinePoints S.toGrp A),
      f.toRingHom.FaithfullyFlat ∧
        (Lie.characterValue a t : A) = f (1 + TrivSqZeroExt.inr (1 : k)) := by
  obtain ⟨D, hD, ν, hν⟩ := hS.exists_pairing_eq_pos ha
  let e : DualNumber k := 1 + TrivSqZeroExt.inr (1 : k)
  let P : (DualNumber k)[X] := X ^ D - C e
  have hP : P.Monic := monic_X_pow_sub_C e hD.ne'
  have hdeg : 0 < P.degree := by
    change 0 < (X ^ D - C e).degree
    rw [degree_X_pow_sub_C hD]
    exact_mod_cast hD
  let A := AdjoinRoot P
  let : Nontrivial A := (AdjoinRoot.nontrivial_iff_of_monic hP).mpr hdeg
  let : Module.Free (DualNumber k) A := hP.free_adjoinRoot
  let f : DualNumber k →ₐ[k] A := IsScalarTower.toAlgHom k (DualNumber k) A
  have hf : f.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hp : AdjoinRoot.root P ^ D = f e := by
    have h := AdjoinRoot.mk_self (f := P)
    change AdjoinRoot.mk P (X ^ D - C e) = 0 at h
    change AdjoinRoot.root P ^ D = AdjoinRoot.of P e
    simpa only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] using h
  have he : IsUnit e := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp [e]
  have hu : IsUnit (AdjoinRoot.root P) :=
    (isUnit_pow_iff hD.ne').mp (hp ▸ he.map f.toRingHom)
  let R := CommAlgCat.of (CommRingCat.of k) A
  let ζ := (Gm.affineUnitsEquiv (CommRingCat.of k) R).symm hu.unit
  refine ⟨A, inferInstance, inferInstance, f, ζ ≫ (CommGroupScheme.groupHom ν).hom.hom, hf, ?_⟩
  rw [Lie.characterValue_cocharacter a ν R, hν, zpow_natCast,
    MulEquiv.apply_symm_apply]
  change Units.coeHom A (hu.unit ^ D) = f e
  rw [map_pow, Units.coeHom_apply, IsUnit.unit_spec, hp]

private theorem hasFpqcMembershipDescent_bot :
    (⊥ : SubgroupFunctor G).HasFpqcMembershipDescent := by
  intro W V q _ _ _ z hz
  rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hz ⊢
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact congrArg (fun p => p.left) (hz.trans (MonObj.comp_one q).symm)

variable [IsAffineHom G.X.hom]

/-- Two tangents with the same infinitesimal torus commutator modulo an fpqc-local
subgroup differ by a tangent of that subgroup. -/
theorem IsTorusCommutatorTangent.sub_mem
    (hS : IsSplitTorus S.toGrp) {i : S.toGrp ⟶ G} {a : characterLattice S} (ha : a ≠ 0)
    {N : SubgroupFunctor G} (hN : N.HasFpqcMembershipDescent)
    {v : rationalPoints G} {X Y : Additive (lieKernel G k)}
    (hX : IsTorusCommutatorTangent i a N v X)
    (hY : IsTorusCommutatorTangent i a N v Y) :
    X - Y ∈ tangentSubmodule N := by
  obtain ⟨A, hA, hkA, f, t, hf, ht⟩ := exists_torusCommutatorTest hS ha
  let q := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op
  let : QuasiCompact q.left := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom f.toRingHom))
    infer_instance
  obtain ⟨hflat, hsurj⟩ :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom f.toRingHom)).mpr hf
  let : Flat q.left := hflat
  let : Surjective q.left := hsurj
  rw [mem_tangentSubmodule]
  apply hN q
  let vA := Lie.affineMap G (Algebra.ofId k A)
    (GaloisPointComparison.rationalCoeffEquiv k G v)
  let c := (t ≫ i.hom.hom) * vA * (t ≫ i.hom.hom)⁻¹ * vA⁻¹
  have hx := hX A f t ht
  have hy := hY A f t ht
  change (Lie.affineMap G f X.toMul.val)⁻¹ * c ∈ N.carrier _ at hx
  change (Lie.affineMap G f Y.toMul.val)⁻¹ * c ∈ N.carrier _ at hy
  have h := (N.carrier _).mul_mem hy ((N.carrier _).inv_mem hx)
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
  change Lie.affineMap G f (X - Y).toMul.val ∈ N.carrier _
  rw [sub_eq_neg_add, toMul_add, toMul_neg, Subgroup.coe_mul, Subgroup.coe_inv,
    map_mul, map_inv]
  exact h

/-- The infinitesimal torus commutator without a modulus determines the tangent. -/
theorem IsTorusCommutatorTangent.eq_of_bot
    (hS : IsSplitTorus S.toGrp) {i : S.toGrp ⟶ G} {a : characterLattice S} (ha : a ≠ 0)
    {v : rationalPoints G} {X Y : Additive (lieKernel G k)}
    (hX : IsTorusCommutatorTangent i a ⊥ v X)
    (hY : IsTorusCommutatorTangent i a ⊥ v Y) : X = Y := by
  have h := hX.sub_mem hS ha hasFpqcMembershipDescent_bot hY
  rwa [tangentSubmodule_bot, Submodule.mem_bot, sub_eq_zero] at h

/-- The infinitesimal torus commutator modulo the doubled root determines the tangent
of weight `a` when the doubled root has no higher multiples. -/
theorem IsTorusCommutatorTangent.eq_of_double [Smooth G.X.hom]
    (hS : IsSplitTorus S.toGrp) {i : S.toGrp ⟶ G} {a : characterLattice S} (ha : a ≠ 0)
    (hhigh : HasNoHigherRoots i (2 • a))
    {v : rationalPoints G} {X Y : weightSpace i a}
    (hX : IsTorusCommutatorTangent i a (subgroup i (2 • a)) v X)
    (hY : IsTorusCommutatorTangent i a (subgroup i (2 • a)) v Y) : X = Y := by
  have h₂ : 2 • a ≠ 0 := hS.nsmul_ne_zero ha (by decide)
  obtain ⟨W, j, hj, _⟩ := subgroup_isSmoothConnectedClosed_of_ne_zero hS i (2 • a) h₂
  let : Mono j.hom.hom := hj.1
  have hN : (subgroup i (2 • a)).HasFpqcMembershipDescent :=
    hj.2 ▸ SubgroupFunctor.hasFpqcMembershipDescent_range j
  have h := hX.sub_mem hS ha hN hY
  rw [tangentSubmodule_eq_weightSpace_of_noHigherRoots hS i h₂ hhigh] at h
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (Submodule.mem_bot k).mp ((disjoint_weightSpace_two_nsmul hS i ha).le_bot
    ⟨(weightSpace i a).sub_mem X.property Y.property, h⟩)

end Langlands.GroupScheme.RelativeRoot
