import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.Endoscopy.Weighted.RootsOfUnityTwist
import Langlands.GroupScheme.HopfPrimitiveQuotient

/-! # The grades of the roots-of-unity action through `α` are eigenspaces of `Lie(α)` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.FiniteOrderAction

variable {K : Type u} [Field K] {m : ℕ} [NeZero m] {ζ : K}

/-- On a test scheme on which the label of a point `h` of `D(ZMod m)` is constantly `i`, the
generator value of `h` is the section `ζ ^ i`. -/
theorem pointUnit_eq_of_label (hζ : IsPrimitiveRoot ζ m) {T : Over (Spec (CommRingCat.of K))}
    (h : T ⟶ (rootsGroup K m).X) {i : ZMod m} (hh : ∀ x, pointLabel hζ h x = i) :
    pointUnit h = zetaSection ζ T ^ i.val := by
  have hm : (m : K) ≠ 0 := hζ.neZero'.out
  apply Endoscopy.Weighted.GradedNilpotent.eq_of_pow_eq_one_of_Γevaluation_eq (NeZero.pos m)
  · intro x
    let φ : K →+* T.left.residueField x :=
      (T.left.Γevaluation x).hom.comp (algebraMap (CommRingCat.of K) (sections T))
    rw [← map_natCast φ m]
    exact (map_ne_zero_iff φ φ.injective).mpr hm
  · exact pointUnit_pow h
  · rw [← Endoscopy.Weighted.GradedNilpotent.zetaSection_pow]
    exact Endoscopy.Weighted.GradedNilpotent.zetaSection_pow_eq_one
      (Endoscopy.Weighted.GradedNilpotent.pow_val_pow_eq_one hζ.pow_eq_one i)
  · intro x
    rw [(pointLabel_eq_iff hζ h).mp (hh x), map_pow]

/-- The generator value of the point `i ↦ ζ ^ i` is the section `ζ`. -/
theorem pointUnit_zetaPoint (hζ : IsPrimitiveRoot ζ m) (T : Over (Spec (CommRingCat.of K))) :
    pointUnit (zetaPoint hζ T) = zetaSection ζ T := by
  change (((pointChar T) ((pointChar T).symm (zetaChar hζ T)) _ : (sections T)ˣ) :
    sections T) = _
  rw [MulEquiv.apply_symm_apply]
  change ((zetaUnit hζ T ^ (1 : ZMod m).val : (sections T)ˣ) : sections T) = _
  rw [ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one (zetaUnit_pow hζ T), pow_one]
  rfl

/-- On the affine test scheme `Spec A`, the section `ζ` is the image of `ζ ∈ A`. -/
theorem zetaSection_algSpec (ζ : K) (A : Type u) [CommRing A] [Algebra (CommRingCat.of K) A] :
    zetaSection ζ ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A))) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap (CommRingCat.of K) A ζ) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of K) A))).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ζ) = _
  rw [HopfPrimitive.appTop_specMap_inv]
  rfl

/-- Pulling back the global function `a` of `Spec A` along the spectrum of an algebra map. -/
theorem algSpec_map_appTop_inv {A B : Type u} [CommRing A] [Algebra (CommRingCat.of K) A]
    [CommRing B] [Algebra (CommRingCat.of K) B] (f : A →ₐ[CommRingCat.of K] B) (a : A) :
    ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (f a) := by
  change (Spec.map (CommRingCat.ofHom f.toRingHom)).appTop _ = _
  rw [HopfPrimitive.appTop_specMap_inv]
  rfl

/-- The value of the character of label `r` of `D(ZMod m)` at an `A`-point `t` is the
`r`-th power of the generator value of `t`. -/
theorem characterValue_evalCharacter {A : Type u} [CommRing A] [Algebra (CommRingCat.of K) A]
    (t : Lie.AffinePoints (rootsGroup K m) A) (r : ZMod m) :
    ((Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of K)
        (ULift.{u} (ZMod m)) (ULift.up r)) t : Aˣ) : A) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (pointUnit t ^ r.val) := by
  rw [Lie.characterValue, Gm.affinePointsEquiv_val]
  congr 1
  erw [DiagonalizableCharacter.evalCharacter_apply]
  change ((pointChar _ t (Multiplicative.ofAdd (ULift.up r)) :
      (sections ((algSpec (CommRingCat.of K)).obj
        (op (CommAlgCat.of (CommRingCat.of K) A))))ˣ) :
      sections ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) A)))) = _
  rw [← Endoscopy.Weighted.GradedNilpotent.ofAdd_one_pow_val (Multiplicative.ofAdd (ULift.up r)),
    map_pow, Units.val_pow_eq_pow_val]
  rfl

/-- Two epsilon scalings of `Spec A[ε]` agree after a morphism `f` from a test scheme along
which the two scalars have the same image. -/
theorem comp_epsilonScale_eq {A : Type u} [CommRing A] [Algebra (CommRingCat.of K) A]
    {U : Over (Spec (CommRingCat.of K))}
    (f : U ⟶ (algSpec (CommRingCat.of K)).obj
      (op (CommAlgCat.of (CommRingCat.of K) (DualNumber A)))) {c c' : A}
    (h : f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv
        (TrivSqZeroExt.inl c)) =
      f.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv
        (TrivSqZeroExt.inl c'))) :
    f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c)).op =
      f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c')).op := by
  have e (d : A) (z : DualNumber A) :
      GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) d z =
        TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inl d * TrivSqZeroExt.inr z.snd := by
    apply TrivSqZeroExt.ext <;>
      simp [GeneralLinear.DualNumber.epsilonScaleAlg]
  apply Over.OverMorphism.ext
  apply ext_of_isAffine
  rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  obtain ⟨z, rfl⟩ : ∃ z, (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv z = s :=
    ⟨_, Iso.hom_inv_id_apply _ _⟩
  change f.left.appTop (((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c)).op).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv z)) =
      f.left.appTop (((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom
        (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K) c')).op).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv z))
  rw [algSpec_map_appTop_inv, algSpec_map_appTop_inv, e c, e c']
  simp only [map_add, map_mul]
  rw [h]

end Langlands.GroupScheme.FiniteOrderAction

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.GroupScheme Langlands.GroupScheme.FiniteOrderAction

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {m : ℕ} [NeZero m] {ζ : K}

/-- A vector of the grade `r` is scaled by `ζ ^ r` under `Lie(α)`. -/
theorem targetMapLinear_eq_of_mem_grade (hζ : IsPrimitiveRoot ζ m) (α : Aut G)
    (hα : α ^ m = 1) {r : ZMod m} {X : Additive (lieKernel G K)}
    (hX : X ∈ GradedNilpotent.grade (rootsAction K m hζ α hα) r) :
    Lie.targetMapLinear α.asIso.hom K X = ζ ^ r.val • X := by
  let T₀ := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) K))
  have key := (AutomorphicAction.mem_lieWeightSpace.mp hX) K (zetaPoint hζ T₀)
  have hid : lieKernelMapLinear G (Algebra.ofId (CommRingCat.of K) K) X = X := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    have h : Algebra.ofId (CommRingCat.of K) K = AlgHom.id (CommRingCat.of K) K := by ext
    rw [h, lieKernelMap_id]
  have hc : ((Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of K)
      (ULift.{u} (ZMod m)) (ULift.up r)) (zetaPoint hζ T₀) : Kˣ) : K) = ζ ^ r.val := by
    rw [characterValue_evalCharacter, pointUnit_zetaPoint,
      ← Endoscopy.Weighted.GradedNilpotent.zetaSection_pow, zetaSection_algSpec,
      Iso.inv_hom_id_apply]
    rfl
  erw [Category.comp_id] at key
  rw [hid, hc] at key
  rw [← key]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [lieKernelTargetLinear_val, AutomorphicAction.differential_val, rootsAction_act]
  have e := comp_actPoints_of_label hζ α (Lie.constant (rootsGroup K m) (zetaPoint hζ T₀))
    X.toMul.val (𝟙 _) (i := 1) (fun x => by
      change pointLabel hζ ((algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom _ K K)).op ≫ zetaPoint hζ T₀) x = 1
      rw [pointLabel_comp, pointLabel_zetaPoint])
  rw [Category.id_comp, Category.id_comp, ZMod.val_one_eq_one_mod, powHom_mod α hα,
    powHom_one] at e
  exact e.symm

/-- A vector scaled by `ζ ^ r` under `Lie(α)` lies in the grade `r`. -/
theorem mem_grade_of_targetMapLinear_eq (hζ : IsPrimitiveRoot ζ m) (α : Aut G)
    (hα : α ^ m = 1) {r : ZMod m} {X : Additive (lieKernel G K)}
    (hX : Lie.targetMapLinear α.asIso.hom K X = ζ ^ r.val • X) :
    X ∈ GradedNilpotent.grade (rootsAction K m hζ α hα) r := by
  refine AutomorphicAction.mem_lieWeightSpace.mpr fun A _ _ t => ?_
  let Z := lieKernelMapLinear G (Algebra.ofId (CommRingCat.of K) A) X
  let d : A := algebraMap (CommRingCat.of K) A ζ
  have hZ : Lie.targetMapLinear α.asIso.hom A Z = d ^ r.val • Z := by
    change Lie.targetMapLinear α.asIso.hom A
      (lieKernelMapLinear G (Algebra.ofId (CommRingCat.of K) A) X) = _
    rw [lieKernelTargetLinear_map, hX, LinearMap.map_smulₛₗ]
    change algebraMap (CommRingCat.of K) A (ζ ^ r.val) • Z = _
    rw [map_pow]
  have hpow : ∀ (k : ℕ) (W : Additive (lieKernel G A)),
      Lie.targetMapLinear α.asIso.hom A W = d ^ r.val • W →
        W.toMul.val ≫ powHom α k = ((d ^ r.val) ^ k • W).toMul.val := by
    intro k
    induction k with
    | zero =>
      intro W _
      rw [powHom_zero, Category.comp_id, pow_zero, one_smul]
    | succ k ih =>
      intro W hW
      have hW' : Lie.targetMapLinear α.asIso.hom A (d ^ r.val • W) =
          d ^ r.val • (d ^ r.val • W) := by
        rw [map_smul, hW]
      have e : W.toMul.val ≫ α.asIso.hom.hom.hom = (d ^ r.val • W).toMul.val := by
        rw [← hW]
        rfl
      rw [powHom_add α k 1, ← Category.assoc, powHom_one, e, ih _ hW', smul_smul, ← pow_succ]
  erw [Category.comp_id]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [AutomorphicAction.differential_val, rootsAction_act]
  apply ConstantFinite.hom_ext_of_const (pointLabel hζ (Lie.constant (rootsGroup K m) t))
  intro U f i hf
  rw [comap_eq_const_iff] at hf
  rw [comp_actPoints_of_label hζ α _ _ f hf, hpow i.val Z hZ]
  simp only [lieKernel_smul_toMul, lieKernelScale_val, Lie.affineMap_apply]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply comp_epsilonScale_eq
  let incl := (algSpec (CommRingCat.of K)).map
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A)).op
  have hincl (a : A) :
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).inv (TrivSqZeroExt.inl a) =
        incl.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) :=
    (algSpec_map_appTop_inv (TrivSqZeroExt.inlAlgHom (CommRingCat.of K) A A) a).symm
  have hlabel : ∀ x, pointLabel hζ ((f ≫ incl) ≫ t) x = i := by
    intro x
    rw [Category.assoc, pointLabel_comp]
    exact hf x
  have hu := pointUnit_eq_of_label hζ ((f ≫ incl) ≫ t) hlabel
  rw [pointUnit_comp] at hu
  have hd : (d ^ r.val) ^ i.val = algebraMap (CommRingCat.of K) A (ζ ^ (r.val * i.val)) := by
    rw [map_pow, pow_mul]
  rw [hincl, hincl, characterValue_evalCharacter, Iso.hom_inv_id_apply, hd,
    ← zetaSection_algSpec, Endoscopy.Weighted.GradedNilpotent.zetaSection_pow]
  change (f ≫ incl).left.appTop (zetaSection ζ _ ^ (r.val * i.val)) =
    (f ≫ incl).left.appTop (pointUnit t ^ r.val)
  rw [map_pow, map_pow, hu, ← zetaSection_comp, ← pow_mul, Nat.mul_comm i.val r.val]

/-- **The grades of the action of `μ_m` through `α` are the eigenspaces of `Lie(α)`.** -/
theorem rootsGrade : RootsGradeStatement.{u} := by
  intro K _ G _ m _ ζ hζ α hα n X
  have hn : ζ ^ n = ζ ^ (n : ZMod m).val := by
    have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
    rw [← zpow_natCast, ZMod.val_intCast]
    conv_lhs => rw [← Int.emod_add_mul_ediv n m]
    rw [zpow_add₀ h0, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  rw [hn]
  exact ⟨targetMapLinear_eq_of_mem_grade hζ α hα, mem_grade_of_targetMapLinear_eq hζ α hα⟩

end Langlands.Endoscopy.Weighted.Facet
