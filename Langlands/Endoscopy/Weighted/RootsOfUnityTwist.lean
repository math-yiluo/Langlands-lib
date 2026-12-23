import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.Endoscopy.Weighted.AssociatedCocharacterData
import Langlands.GroupScheme.AutomorphicActionPointIso
import Langlands.GroupScheme.Lie.ActionBaseChange
import Langlands.GroupScheme.Torus.SolvableFixedContainmentConnectedReduction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Torus.DiagonalizableCharacterProof
import Langlands.GroupScheme.Torus.KernelDiagonalizable
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- A global section of a scheme that is nonzero at every point is a unit. -/
theorem isUnit_of_Γevaluation_ne_zero {X : Scheme.{u}} {s : Γ(X, ⊤)}
    (hs : ∀ x, X.Γevaluation x s ≠ 0) : IsUnit s := by
  apply X.toRingedSpace.isUnit_of_isUnit_germ ⊤ s
  intro x hx
  exact (X.mem_basicOpen s x hx).mp
    ((X.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x hx s).mp (hs x))

/-- Two `m`-th roots of unity among the global sections of a scheme on which `m` is invertible
are equal once they agree at every point. -/
theorem eq_of_pow_eq_one_of_Γevaluation_eq {X : Scheme.{u}} {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ x, (m : X.residueField x) ≠ 0) {u w : Γ(X, ⊤)} (hu : u ^ m = 1) (hw : w ^ m = 1)
    (h : ∀ x, X.Γevaluation x u = X.Γevaluation x w) : u = w := by
  set v := u * w ^ (m - 1) with hv
  have hvm : v ^ m = 1 := by
    rw [hv, mul_pow, hu, one_mul, ← pow_mul, mul_comm (m - 1) m, pow_mul, hw, one_pow]
  have hvx : ∀ x, X.Γevaluation x v = 1 := by
    intro x
    rw [hv, map_mul, map_pow, h x, ← pow_succ', Nat.sub_add_cancel hm0, ← map_pow, hw, map_one]
  have hs : IsUnit (∑ i ∈ Finset.range m, v ^ i) := by
    apply isUnit_of_Γevaluation_ne_zero
    intro x
    rw [map_sum]
    simp only [map_pow, hvx x, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    exact hm x
  have h1 : v = 1 := by
    have e := geom_sum_mul v m
    rw [hvm, sub_self] at e
    exact sub_eq_zero.mp ((hs.mul_right_eq_zero).mp e)
  calc u = u * w ^ m := by rw [hw, mul_one]
    _ = v * w := by rw [hv, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm0]
    _ = w := by rw [h1, one_mul]

/-! ### Points of the base change of `μ_m` -/

section Twist

variable (k : Type u) [Field k] {m : ℕ} [NeZero m] (L : Type u) [Field L] [Algebra k L]

/-- The value at the generator `1 ∈ ℤ/m` of the character attached to a point of the base change
of `μ_m` to `L`. -/
def baseChangeRootUnit {T : Over (Spec (CommRingCat.of L))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X) : Γ(T.left, ⊤) :=
  FiniteOrderAction.pointUnit (K := k) (m := m) (T := (Over.map (algebraBaseMap k L)).obj T)
    (baseChangePointsEquiv (algebraBaseMap k L) (FiniteOrderAction.rootsGroup k m) T h)

variable {k L}

omit [NeZero m] in
/-- The generator value of a point of the base change of `μ_m` is an `m`-th root of unity. -/
theorem baseChangeRootUnit_pow {T : Over (Spec (CommRingCat.of L))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X) : baseChangeRootUnit k L h ^ m = 1 :=
  FiniteOrderAction.pointUnit_pow _

omit [NeZero m] in
/-- Generator values pull back along morphisms of test schemes. -/
theorem baseChangeRootUnit_comp {T U : Over (Spec (CommRingCat.of L))} (f : U ⟶ T)
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X) :
    baseChangeRootUnit k L (f ≫ h) = f.left.appTop (baseChangeRootUnit k L h) := by
  unfold baseChangeRootUnit
  rw [baseChangePointsEquiv_naturality, FiniteOrderAction.pointUnit_comp]
  rfl

omit [NeZero m] in
/-- Every element of `ℤ/m`, written multiplicatively, is a power of the generator `1`. -/
theorem ofAdd_one_pow_val (i : Multiplicative (ULift.{u} (ZMod m))) [NeZero m] :
    Multiplicative.ofAdd (ULift.up (1 : ZMod m)) ^ i.toAdd.down.val = i := by
  apply Multiplicative.toAdd.injective
  apply ULift.ext
  change (i.toAdd.down.val • ULift.up.{u} (1 : ZMod m)).down = i.toAdd.down
  rw [ULift.smul_down, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- A point of the base change of `μ_m` is determined by its generator value. -/
theorem baseChangeRoot_ext {T : Over (Spec (CommRingCat.of L))}
    {h h' : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X}
    (e : baseChangeRootUnit k L h = baseChangeRootUnit k L h') : h = h' := by
  apply (baseChangePointsEquiv (algebraBaseMap k L) (FiniteOrderAction.rootsGroup k m) T).injective
  apply (FiniteOrderAction.pointChar ((Over.map (algebraBaseMap k L)).obj T)).injective
  apply MonoidHom.ext
  intro i
  rw [← ofAdd_one_pow_val i, map_pow, map_pow]
  congr 1
  exact Units.ext e

omit [NeZero m] in
/-- The image of an `m`-th root of unity of `L` in the global sections is an `m`-th root of
unity. -/
theorem zetaSection_pow_eq_one {T : Over (Spec (CommRingCat.of L))} {ζ : L} (hζ : ζ ^ m = 1) :
    FiniteOrderAction.zetaSection ζ T ^ m = 1 := by
  have := congrArg (algebraMap (CommRingCat.of L) (FiniteOrderAction.sections T)) hζ
  rwa [map_pow, map_one] at this

/-- The image of an `m`-th root of unity `ζ ∈ L` in the global units of a test scheme over `L`. -/
def rootUnitAt (T : Over (Spec (CommRingCat.of L))) {ζ : L} (hζ : ζ ^ m = 1) :
    (Γ(T.left, ⊤))ˣ :=
  Units.ofPowEqOne (FiniteOrderAction.zetaSection ζ T) m (zetaSection_pow_eq_one hζ)
    (NeZero.ne m)

variable (k) in
/-- The point `i ↦ ζ ^ i` of the base change of `μ_m` to `L` on a test scheme over `L`, for an
`m`-th root of unity `ζ ∈ L`. -/
def rootPointAt (T : Over (Spec (CommRingCat.of L))) (ζ : L) (hζ : ζ ^ m = 1) :
    T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X :=
  (baseChangePointsEquiv (algebraBaseMap k L) (FiniteOrderAction.rootsGroup k m) T).symm
    ((FiniteOrderAction.pointChar ((Over.map (algebraBaseMap k L)).obj T)).symm
      (FiniteOrderAction.powChar (rootUnitAt T hζ) (Units.pow_ofPowEqOne _ _)))

/-- The generator value of the point `i ↦ ζ ^ i` is `ζ`. -/
theorem baseChangeRootUnit_rootPointAt (T : Over (Spec (CommRingCat.of L))) (ζ : L)
    (hζ : ζ ^ m = 1) :
    baseChangeRootUnit k L (rootPointAt k T ζ hζ) = FiniteOrderAction.zetaSection ζ T := by
  unfold baseChangeRootUnit rootPointAt FiniteOrderAction.pointUnit
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change ((rootUnitAt T hζ ^ (1 : ZMod m).val : (Γ(T.left, ⊤))ˣ) : Γ(T.left, ⊤)) = _
  rw [ZMod.val_one_eq_one_mod,
    FiniteOrderAction.pow_mod_of_pow_eq_one
      (show rootUnitAt T hζ ^ m = 1 from Units.pow_ofPowEqOne _ _), pow_one]
  rfl

omit [NeZero m] in
/-- The image of `ζ ^ n` in the global sections is the `n`-th power of the image of `ζ`. -/
theorem zetaSection_pow (ζ : L) (n : ℕ) (T : Over (Spec (CommRingCat.of L))) :
    FiniteOrderAction.zetaSection (ζ ^ n) T = FiniteOrderAction.zetaSection ζ T ^ n :=
  map_pow (algebraMap (CommRingCat.of L) (FiniteOrderAction.sections T)) ζ n

omit [NeZero m] in
/-- Powers of an `m`-th root of unity are `m`-th roots of unity. -/
theorem pow_val_pow_eq_one {ζ : L} (hζ : ζ ^ m = 1) (i : ZMod m) : (ζ ^ i.val) ^ m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

/-- On a test scheme `U → T` on which the label of a point `h` of the base change of `μ_m`,
relative to a primitive `m`-th root of unity `ζ ∈ L`, is constantly `i`, the restriction of `h`
is the point of `ζ ^ i`. -/
theorem comp_eq_rootPointAt_of_label {ζ : L} (hζ : IsPrimitiveRoot ζ m) (hm : (m : L) ≠ 0)
    {T U : Over (Spec (CommRingCat.of L))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X) (f : U ⟶ T) {i : ZMod m}
    (hf : ∀ x, FiniteOrderAction.rootLabel (baseChangeRootUnit k L h)
      (FiniteOrderAction.zetaSection ζ T) (baseChangeRootUnit_pow h)
      (FiniteOrderAction.isPrimitiveRoot_zetaSection hζ T) (f.left x) = i) :
    f ≫ h = rootPointAt k U (ζ ^ i.val) (pow_val_pow_eq_one hζ.pow_eq_one i) := by
  apply baseChangeRoot_ext
  rw [baseChangeRootUnit_comp, baseChangeRootUnit_rootPointAt]
  apply eq_of_pow_eq_one_of_Γevaluation_eq (NeZero.pos m)
  · intro x
    let φ : L →+* U.left.residueField x :=
      (U.left.Γevaluation x).hom.comp
        (algebraMap (CommRingCat.of L) (FiniteOrderAction.sections U))
    rw [← map_natCast φ m]
    exact (map_ne_zero_iff φ φ.injective).mpr hm
  · rw [← map_pow, baseChangeRootUnit_pow, map_one]
  · exact zetaSection_pow_eq_one (pow_val_pow_eq_one hζ.pow_eq_one i)
  · intro x
    rw [← Scheme.Γevaluation_naturality_apply, FiniteOrderAction.rootLabel_spec
      (baseChangeRootUnit_pow h) (FiniteOrderAction.isPrimitiveRoot_zetaSection hζ T) (f.left x),
      hf x, map_pow,
      Scheme.Γevaluation_naturality_apply, ← FiniteOrderAction.zetaSection_comp, zetaSection_pow,
      map_pow]

variable (k) in
/-- The `L`-point `i ↦ ζ ^ i` of the base change of `μ_m` to `L`. -/
def rootBasePoint (ζ : L) (hζ : ζ ^ m = 1) :
    Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).X :=
  rootPointAt k _ ζ hζ

/-- Pulling back the `L`-point `i ↦ ζ ^ i` to a test scheme gives the point `i ↦ ζ ^ i`. -/
theorem constantPoint_rootBasePoint (ζ : L) (hζ : ζ ^ m = 1) (T : Over (Spec (CommRingCat.of L))) :
    ((GroupScheme.baseChange (algebraBaseMap k L)).obj
      (FiniteOrderAction.rootsGroup k m)).constantPoint (rootBasePoint k ζ hζ) T =
      rootPointAt k T ζ hζ := by
  apply baseChangeRoot_ext
  rw [GroupScheme.constantPoint, baseChangeRootUnit_comp, rootBasePoint,
    baseChangeRootUnit_rootPointAt, baseChangeRootUnit_rootPointAt]
  exact (FiniteOrderAction.zetaSection_comp ζ _).symm

/-! ### The automorphism `θ_ζ` -/

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The automorphism `θ_ζ` of `G_L` by which an `m`-th root of unity `ζ ∈ L` acts through the
base change of an action `a` of `μ_m` on `G`. -/
def rootTwist (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) (ζ : L)
    (hζ : ζ ^ m = 1) :
    (GroupScheme.baseChange (algebraBaseMap k L)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G :=
  (a.baseChange (algebraBaseMap k L)).basePointIso (rootBasePoint k ζ hζ)

/-- On every test scheme, `θ_ζ` is the action of the point `i ↦ ζ ^ i`. -/
theorem comp_rootTwist_hom (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    (ζ : L) (hζ : ζ ^ m = 1) {T : Over (Spec (CommRingCat.of L))}
    (x : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X) :
    x ≫ (rootTwist a ζ hζ).hom.hom.hom =
      (a.baseChange (algebraBaseMap k L)).act (rootPointAt k T ζ hζ) x := by
  rw [rootTwist, AutomorphicAction.comp_basePointIso_hom, constantPoint_rootBasePoint]

/-- The character of `μ_m` of label `r` takes the value `ζ ^ r` at the `L`-point `i ↦ ζ ^ i`. -/
theorem characterValue_rootBasePoint (ζ : L) (hζ : ζ ^ m = 1) (r : ZMod m) :
    (Lie.characterValue
        (DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{u} (ZMod m))
          (ULift.up r))
        (Lie.affineBaseChangeEquiv k L (FiniteOrderAction.rootsGroup k m) L
          (((GroupScheme.baseChange (algebraBaseMap k L)).obj
            (FiniteOrderAction.rootsGroup k m)).constantPoint (rootBasePoint k ζ hζ) _)) : L) =
      ζ ^ r.val := by
  rw [constantPoint_rootBasePoint]
  change ((Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.toMonoidHom
    (Gm.pointsEquiv _ _ (((Lie.affineBaseTestIso k L L).inv ≫
      baseChangePointsEquiv (algebraBaseMap k L) (FiniteOrderAction.rootsGroup k m) _
        (rootPointAt k _ ζ hζ)) ≫ (CommGroupScheme.groupHom
          (DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{u} (ZMod m))
            (ULift.up r))).hom.hom)) : (CommRingCat.of L)ˣ) : L) = _
  rw [DiagonalizableCharacter.evalCharacter_apply, Diagonalizable.characterPointsEquiv_naturality,
    rootPointAt, MulEquiv.apply_symm_apply]
  erw [MulEquiv.apply_symm_apply]
  erw [FiniteOrderAction.powChar_apply]
  · change ((Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.toMonoidHom
      (rootUnitAt ((algSpec (CommRingCat.of L)).obj (Opposite.op (CommAlgCat.of L L))) hζ ^
        r.val) : (CommRingCat.of L)ˣ) : L) = ζ ^ r.val
    have e : ∀ (x : (Γ(Spec (CommRingCat.of L), ⊤))ˣ) (n : ℕ),
        ((Units.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom.toMonoidHom (x ^ n) :
          (CommRingCat.of L)ˣ) : L) =
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom (x : Γ(Spec (CommRingCat.of L), ⊤)) ^ n := by
      intro x n
      simp
    refine (e (rootUnitAt ((algSpec (CommRingCat.of L)).obj (Opposite.op (CommAlgCat.of L L)))
      hζ) r.val).trans ?_
    congr 1
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (((algSpec (CommRingCat.of L)).obj (Opposite.op (CommAlgCat.of L L))).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ζ)) = ζ
    calc _ = ((Spec.map (CommRingCat.ofHom (algebraMap L L))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom) ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ζ) :=
          rfl
      _ = ((Scheme.ΓSpecIso (CommRingCat.of L)).hom ≫ CommRingCat.ofHom (algebraMap L L))
          ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ζ) := by
          rw [Scheme.ΓSpecIso_naturality]
      _ = ζ := by simp
  · exact Units.pow_ofPowEqOne _ _

attribute [local instance] baseChange_isAffineHom

/-- `θ_ζ` multiplies the base change to `L` of an element of grade `r` by `ζ ^ r`. -/
theorem targetMapLinear_rootTwist_of_mem_grade [IsAffineHom G.X.hom]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) (ζ : L) (hζ : ζ ^ m = 1)
    {r : ZMod m} {X : Additive (lieKernel G k)} (hX : X ∈ grade a r) :
    Lie.targetMapLinear (rootTwist a ζ hζ).hom L (lieBaseChange k L G X) =
      (ζ ^ r.val) • lieBaseChange k L G X := by
  rw [lieBaseChange, rootTwist, AutomorphicAction.targetMapLinear_basePointIso]
  apply (Lie.kernelBaseChangeLinearEquiv k L G L).injective
  rw [AutomorphicAction.differential_baseChange, map_smul, LinearEquiv.apply_symm_apply,
    ← characterValue_rootBasePoint (k := k) ζ hζ r]
  have key := (AutomorphicAction.mem_lieWeightSpace.mp hX) L
    (Lie.affineBaseChangeEquiv k L (FiniteOrderAction.rootsGroup k m) L
      (((GroupScheme.baseChange (algebraBaseMap k L)).obj
        (FiniteOrderAction.rootsGroup k m)).constantPoint (rootBasePoint k ζ hζ) _))
  erw [Category.comp_id] at key
  exact key

/-! ### Points fixed by every `θ_ζ` -/

/-- A point of `G_L` fixed by `θ_ξ` for every `m`-th root of unity `ξ ∈ L` is fixed by the base
change of the action, provided `L` contains a primitive `m`-th root of unity and `m ≠ 0` in
`L`. -/
theorem isFixed_baseChange_of_comp_rootTwist
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) (hm : (m : L) ≠ 0) {T : Over (Spec (CommRingCat.of L))}
    (g : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X)
    (hg : ∀ (ξ : L) (hξ : ξ ^ m = 1), g ≫ (rootTwist a ξ hξ).hom.hom.hom = g) :
    (a.baseChange (algebraBaseMap k L)).IsFixed g := by
  intro T' b' h
  apply ConstantFinite.hom_ext_of_const (FiniteOrderAction.rootLabel (baseChangeRootUnit k L h)
    (FiniteOrderAction.zetaSection ζ T') (baseChangeRootUnit_pow h)
    (FiniteOrderAction.isPrimitiveRoot_zetaSection hζ T'))
  intro U f i hf
  rw [FiniteOrderAction.comap_eq_const_iff] at hf
  rw [AutomorphicAction.naturality, comp_eq_rootPointAt_of_label hζ hm h f hf,
    ← comp_rootTwist_hom, Category.assoc, Category.assoc, hg]

/-- A homomorphism `𝔾_m → G_L` fixed by `θ_ξ` for every `m`-th root of unity `ξ ∈ L` factors
through the base change of the identity component `C⁰` of the fixed group scheme `C` of the
action, provided `L` contains a primitive `m`-th root of unity and `m ≠ 0` in `L`. -/
theorem exists_comp_eq_of_comp_rootTwist
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    {j : C ⟶ G} (hj : a.fixedSubgroup.IsRepresentedBy j) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) (hm : (m : L) ≠ 0)
    (φ₀ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφ : ∀ (ξ : L) (hξ : ξ ^ m = 1), φ₀ ≫ (rootTwist a ξ hξ).hom = φ₀) :
    ∃ ψ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
        (GroupScheme.baseChange (algebraBaseMap k L)).obj (identityComponent C),
      ψ ≫ (GroupScheme.baseChange (algebraBaseMap k L)).map (identityComponentι C ≫ j) = φ₀ := by
  have hfix : (a.baseChange (algebraBaseMap k L)).IsFixed φ₀.hom.hom :=
    isFixed_baseChange_of_comp_rootTwist a hζ hm φ₀.hom.hom (fun ξ hξ => by
      rw [← Grp.comp_hom_hom, hφ ξ hξ])
  have hjL := hj.baseChange (algebraBaseMap k L)
  rw [← AutomorphicAction.fixedSubgroup_baseChange] at hjL
  have hle : SubgroupFunctor.range φ₀ ≤ (a.baseChange (algebraBaseMap k L)).fixedSubgroup := by
    rw [SubgroupFunctor.le_def]
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact (a.baseChange (algebraBaseMap k L)).fixedSubgroup.comp_mem y hfix
  have : ConnectedSpace (Gm (Spec (CommRingCat.of L))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  refine ⟨IdentityComponent.factor _ (SubgroupFunctor.IsRepresentedBy.factorHom hjL φ₀ hle) ≫
    (IdentityComponent.baseChangeIso C (algebraMap k L)).inv, ?_⟩
  rw [Functor.map_comp, Category.assoc, IdentityComponent.baseChangeIso_inv_comp_assoc,
    IdentityComponent.factor_identityComponentι_assoc,
    SubgroupFunctor.IsRepresentedBy.factorHom_comp]

/-- Over a separably closed field `L` in which `m` is invertible, a homomorphism `𝔾_m → G_L`
fixed by `θ_ξ` for every `m`-th root of unity `ξ ∈ L` factors through the base change of the
identity component `C⁰` of the fixed group scheme `C` of the action. -/
theorem exists_comp_eq_of_comp_rootTwist_of_isSepClosed [IsSepClosed L]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    {j : C ⟶ G} (hj : a.fixedSubgroup.IsRepresentedBy j) (hm : (m : k) ≠ 0)
    (φ₀ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hφ : ∀ (ξ : L) (hξ : ξ ^ m = 1), φ₀ ≫ (rootTwist a ξ hξ).hom = φ₀) :
    ∃ ψ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶
        (GroupScheme.baseChange (algebraBaseMap k L)).obj (identityComponent C),
      ψ ≫ (GroupScheme.baseChange (algebraBaseMap k L)).map (identityComponentι C ≫ j) = φ₀ := by
  have hmL : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L) m]
    exact (map_ne_zero_iff _ (algebraMap k L).injective).mpr hm
  have : NeZero (m : L) := ⟨hmL⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L m
  exact exists_comp_eq_of_comp_rootTwist a hj hζ hmL φ₀ hφ

end Twist

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
