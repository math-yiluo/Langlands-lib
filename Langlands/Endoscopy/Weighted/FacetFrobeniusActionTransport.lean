import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.Endoscopy.Weighted.RootsOfUnityTwist
import Langlands.GroupScheme.Torus.RelativeCentralizerSmooth
import Langlands.GroupScheme.Torus.SolvableFixedContainmentConnectedReduction
import Langlands.GroupScheme.Torus.DiagonalizableBaseChange
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential
import Langlands.GroupScheme.Lie.ActionBaseChange

/-! # Frobenius-form actions from a compatible action over the residue field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W}

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance transportAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- An isomorphism of group schemes followed by its inverse on points. -/
theorem comp_inv_hom_hom {S : Scheme.{r}} {G H : GroupScheme S} (e : G ≅ H) {T : Over S}
    (x : T ⟶ H.X) : (x ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = x := by
  rw [Category.assoc]
  change x ≫ (e.inv ≫ e.hom).hom.hom = x
  rw [e.inv_hom_id]
  exact Category.comp_id x

/-- An isomorphism of group schemes composed with its inverse, on the underlying schemes. -/
@[reassoc]
theorem inv_hom_comp_hom_hom {S : Scheme.{r}} {G H : GroupScheme S} (e : G ≅ H) :
    e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 H.X := by
  change (e.inv ≫ e.hom).hom.hom = 𝟙 H.X
  rw [e.inv_hom_id]
  rfl

omit [Finite k] in
/-- The generator value of the unit point of the base change of `μ_m` is `1`. -/
theorem baseChangeRootUnit_one {m : ℕ} {T : Over (Spec (CommRingCat.of kbar))} :
    baseChangeRootUnit k kbar
      (1 : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj
        (FiniteOrderAction.rootsGroup k m)).X) = 1 := by
  unfold baseChangeRootUnit
  rw [map_one, FiniteOrderAction.pointUnit_one]

omit [Finite k] in
/-- Generator values of points of the base change of `μ_m` are multiplicative. -/
theorem baseChangeRootUnit_mul {m : ℕ} {T : Over (Spec (CommRingCat.of kbar))}
    (h h' : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj
      (FiniteOrderAction.rootsGroup k m)).X) :
    baseChangeRootUnit k kbar (h * h') =
      baseChangeRootUnit k kbar h * baseChangeRootUnit k kbar h' := by
  unfold baseChangeRootUnit
  rw [map_mul, FiniteOrderAction.pointUnit_mul]

omit [Finite k] in
/-- Extending an element of the Lie algebra over `k` to the algebraic closure and then to an
algebra `B` over it agrees, through the base-change identification, with its extension to `B`. -/
theorem kernelBaseChange_extend {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {B : Type r} [CommRing B] [Algebra kbar B] [Algebra k B] [IsScalarTower k kbar B]
    (X : Additive (lieKernel G k)) :
    Lie.kernelBaseChangeLinearEquiv k kbar G B
        (lieKernelMapLinear (extG G) (Algebra.ofId kbar B)
          ((Lie.kernelBaseChangeLinearEquiv k kbar G kbar).symm
            (lieKernelMapLinear G (Algebra.ofId k kbar) X))) =
      lieKernelMapLinear G (Algebra.ofId k B) X := by
  rw [Lie.kernelBaseChangeLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  change lieKernelMap G ((Algebra.ofId kbar B).restrictScalars k)
      (lieKernelMap G (Algebra.ofId k kbar) X.toMul) =
    lieKernelMap G (Algebra.ofId k B) X.toMul
  have hf : Algebra.ofId k B =
      ((Algebra.ofId kbar B).restrictScalars k).comp (Algebra.ofId k kbar) :=
    AlgHom.ext (IsScalarTower.algebraMap_apply k kbar B)
  rw [← lieKernelMap_comp, ← hf]

/-- An isomorphism of group schemes followed by its inverse, on points, in the other order. -/
theorem comp_hom_inv_hom {S : Scheme.{r}} {G H : GroupScheme S} (e : G ≅ H) {T : Over S}
    (x : T ⟶ G.X) : (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x :=
  comp_inv_hom_hom e.symm x

namespace GeometricGrading

/-- The canonical identification of the base change of `μ_m` to the algebraic
closure with `μ_m` over the algebraic closure. -/
abbrev rootsIso (Γ : GeometricGrading t v w) :
    (GroupScheme.baseChange (algebraBaseMap k kbar)).obj (FiniteOrderAction.rootsGroup k Γ.m) ≅
      FiniteOrderAction.rootsGroup kbar Γ.m :=
  Diagonalizable.baseChangeIso (algebraBaseMap k kbar) (ULift.{r} (ZMod Γ.m))

/-- The identification of `μ_m` over the algebraic closure preserves the generator value of a
point. -/
theorem pointUnit_comp_rootsIso_hom (Γ : GeometricGrading t v w)
    {T : Over (Spec (CommRingCat.of kbar))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj
      (FiniteOrderAction.rootsGroup k Γ.m)).X) :
    FiniteOrderAction.pointUnit (h ≫ Γ.rootsIso.hom.hom.hom) = baseChangeRootUnit k kbar h := by
  unfold FiniteOrderAction.pointUnit baseChangeRootUnit FiniteOrderAction.pointUnit
  change ((Diagonalizable.characterPointsEquiv _ _ T (h ≫ Γ.rootsIso.hom.hom.hom)
      (Multiplicative.ofAdd (ULift.up 1)) : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) =
    ((Diagonalizable.baseChangeCharacterPointsEquiv (algebraBaseMap k kbar) _ T h
      (Multiplicative.ofAdd (ULift.up 1)) : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))
  rw [Diagonalizable.characterPointsEquiv_baseChangeIso_hom]

/-- The label of a point of the base change of `μ_m` relative to `ζ` is the label of its image
in `μ_m` over the algebraic closure. -/
theorem rootLabel_eq_of_pointLabel (Γ : GeometricGrading t v w)
    {T : Over (Spec (CommRingCat.of kbar))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj
      (FiniteOrderAction.rootsGroup k Γ.m)).X) {x : T.left} {i : ZMod Γ.m}
    (hx : FiniteOrderAction.pointLabel Γ.primitive (h ≫ Γ.rootsIso.hom.hom.hom) x = i) :
    FiniteOrderAction.rootLabel (baseChangeRootUnit k kbar h)
      (FiniteOrderAction.zetaSection Γ.ζ T) (baseChangeRootUnit_pow h)
      (FiniteOrderAction.isPrimitiveRoot_zetaSection Γ.primitive T) x = i := by
  rw [FiniteOrderAction.pointLabel_eq_iff, pointUnit_comp_rootsIso_hom] at hx
  exact (FiniteOrderAction.rootLabel_eq_iff _ _).mpr hx

/-- The character of label `n` of `μ_m` over the algebraic closure takes the same value at a
point as the character of label `n` of `μ_m` over `k` at the corresponding point. -/
theorem characterValue_rootsIso (Γ : GeometricGrading t v w) {B : Type r} [CommRing B]
    [Algebra kbar B] [Algebra k B] [IsScalarTower k kbar B]
    (s : Lie.AffinePoints (FiniteOrderAction.rootsGroup kbar Γ.m) B) (n : ZMod Γ.m) :
    (Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of kbar)
        (ULift.{r} (ZMod Γ.m)) (ULift.up n)) s : B) =
      (Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of k)
        (ULift.{r} (ZMod Γ.m)) (ULift.up n))
        (Lie.affineBaseChangeEquiv k kbar (FiniteOrderAction.rootsGroup k Γ.m) B
          (s ≫ Γ.rootsIso.inv.hom.hom)) : B) := by
  have e : s = (s ≫ Γ.rootsIso.inv.hom.hom) ≫ Γ.rootsIso.hom.hom.hom :=
    (comp_inv_hom_hom _ s).symm
  change ((Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom
      (Gm.pointsEquiv _ _ (s ≫ (CommGroupScheme.groupHom
        (DiagonalizableCharacter.evalCharacter (CommRingCat.of kbar) (ULift.{r} (ZMod Γ.m))
          (ULift.up n))).hom.hom)) : (CommRingCat.of B)ˣ) : B) =
    ((Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom
      (Gm.pointsEquiv _ _ (((Lie.affineBaseTestIso k kbar B).inv ≫
        baseChangePointsEquiv (algebraBaseMap k kbar) (FiniteOrderAction.rootsGroup k Γ.m) _
          (s ≫ Γ.rootsIso.inv.hom.hom)) ≫ (CommGroupScheme.groupHom
        (DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{r} (ZMod Γ.m))
          (ULift.up n))).hom.hom)) : (CommRingCat.of B)ˣ) : B)
  rw [DiagonalizableCharacter.evalCharacter_apply, DiagonalizableCharacter.evalCharacter_apply,
    Diagonalizable.characterPointsEquiv_naturality]
  conv_lhs => rw [e, Diagonalizable.characterPointsEquiv_baseChangeIso_hom]
  rfl

/-- Powers of `ζ` are `m`-th roots of unity. -/
theorem zeta_pow_pow_eq_one (Γ : GeometricGrading t v w) (n : ℕ) : (Γ.ζ ^ n) ^ Γ.m = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, Γ.primitive.pow_eq_one, one_pow]

/-- The integer `m` is nonzero in the algebraic closure. -/
theorem natCast_m_ne_zero (Γ : GeometricGrading t v w) : (Γ.m : kbar) ≠ 0 := by
  rw [← map_natCast (algebraMap k kbar) Γ.m]
  exact (map_ne_zero _).mpr Γ.unit

namespace Form

variable {Γ : GeometricGrading t v w}

/-- An action of `μ_m` on a Frobenius form is compatible with the geometric
grading when its base change, read through `E.ψ` and the identification of
`μ_m` over the algebraic closure, is the action of `μ_m` through `θ`. -/
def ActionCompatible (E : Γ.Form)
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k Γ.m) E.G) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of kbar))}
    (h : T ⟶ ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj
      (FiniteOrderAction.rootsGroup k Γ.m)).X) (g : T ⟶ (extG E.G).X),
    (a.baseChange (algebraBaseMap k kbar)).act h g ≫ E.ψ.hom.hom.hom =
      Γ.action.act (h ≫ Γ.rootsIso.hom.hom.hom) (g ≫ E.ψ.hom.hom.hom)

variable {E : Γ.Form} {a : AutomorphicAction (FiniteOrderAction.rootsGroup k Γ.m) E.G}

/-- If `θ_ζ` is `θ` transported through `E.ψ`, then the point `i ↦ (ζ ^ n) ^ i` acts through
`θ ^ n` transported through `E.ψ`. -/
theorem act_rootPointAt_pow
    (ha : (rootTwist a Γ.ζ Γ.primitive.pow_eq_one).hom = E.ψ.hom ≫ Γ.θ.asIso.hom ≫ E.ψ.inv)
    {U : Over (Spec (CommRingCat.of kbar))} (n : ℕ) (hn : (Γ.ζ ^ n) ^ Γ.m = 1)
    (x : U ⟶ (extG E.G).X) :
    (a.baseChange (algebraBaseMap k kbar)).act (rootPointAt k U (Γ.ζ ^ n) hn) x ≫
        E.ψ.hom.hom.hom =
      x ≫ E.ψ.hom.hom.hom ≫ FiniteOrderAction.powHom Γ.θ n := by
  induction n generalizing x with
  | zero =>
    have e : rootPointAt k U (Γ.ζ ^ 0) hn = 1 := by
      apply baseChangeRoot_ext
      rw [baseChangeRootUnit_rootPointAt, baseChangeRootUnit_one, FiniteOrderAction.zetaSection,
        pow_zero, map_one]
    rw [e, AutomorphicAction.act_one_left, FiniteOrderAction.powHom_zero, Category.comp_id]
  | succ n ih =>
    have e : rootPointAt k U (Γ.ζ ^ (n + 1)) hn =
        rootPointAt k U (Γ.ζ ^ n) (Γ.zeta_pow_pow_eq_one n) *
          rootPointAt k U Γ.ζ Γ.primitive.pow_eq_one := by
      apply baseChangeRoot_ext
      rw [baseChangeRootUnit_mul, baseChangeRootUnit_rootPointAt, baseChangeRootUnit_rootPointAt,
        baseChangeRootUnit_rootPointAt, FiniteOrderAction.zetaSection,
        FiniteOrderAction.zetaSection, FiniteOrderAction.zetaSection, pow_succ, map_mul]
    rw [e, AutomorphicAction.act_mul_left, ih, ← comp_rootTwist_hom, ha,
      FiniteOrderAction.powHom_add, FiniteOrderAction.powHom_one]
    simp only [Grp.comp_hom_hom, Category.assoc]
    rw [inv_hom_comp_hom_hom_assoc]

namespace ActionCompatible

/-- The compatibility of an action with the geometric grading follows from the identification
of `θ_ζ` with `θ` transported through `E.ψ`. -/
theorem of_rootTwist
    (ha : (rootTwist a Γ.ζ Γ.primitive.pow_eq_one).hom = E.ψ.hom ≫ Γ.θ.asIso.hom ≫ E.ψ.inv) :
    E.ActionCompatible a := by
  intro T h g
  apply ConstantFinite.hom_ext_of_const
    (FiniteOrderAction.pointLabel Γ.primitive (h ≫ Γ.rootsIso.hom.hom.hom))
  intro U f i hf
  rw [FiniteOrderAction.comap_eq_const_iff] at hf
  rw [← Category.assoc, AutomorphicAction.naturality,
    comp_eq_rootPointAt_of_label Γ.primitive Γ.natCast_m_ne_zero h f
      (fun x => Γ.rootLabel_eq_of_pointLabel h (hf x)),
    act_rootPointAt_pow ha, GeometricGrading.action, FiniteOrderAction.rootsAction_act,
    FiniteOrderAction.comp_actPoints_of_label _ _ _ _ f hf]
  simp only [Category.assoc]

/-- For a compatible action, a point is fixed by the base-changed action exactly when its image
under `E.ψ` is fixed by the action through `θ`. -/
theorem isFixed_iff (hc : E.ActionCompatible a) {T : Over (Spec (CommRingCat.of kbar))}
    (g : T ⟶ (extG E.G).X) :
    (a.baseChange (algebraBaseMap k kbar)).IsFixed g ↔
      Γ.action.IsFixed (g ≫ E.ψ.hom.hom.hom) := by
  have : IsIso E.ψ.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso E.ψ).hom)
  constructor
  · intro hg T' f h
    have e := hc (h ≫ Γ.rootsIso.inv.hom.hom) (f ≫ g)
    rw [hg T' f, comp_inv_hom_hom] at e
    simpa only [Category.assoc] using e.symm
  · intro hg T' f h
    have e := hc h (f ≫ g)
    rw [Category.assoc f g, hg T' f] at e
    exact (cancel_mono E.ψ.hom.hom.hom).mp (e.trans (Category.assoc _ _ _).symm)

/-- For a compatible action, the fixed subgroup of the base-changed action, carried across
`E.ψ`, is the fixed subgroup of the action through `θ`. -/
theorem fixedSubgroup_comap (hc : E.ActionCompatible a) :
    (a.baseChange (algebraBaseMap k kbar)).fixedSubgroup.comap E.ψ.inv =
      Γ.action.fixedSubgroup := by
  ext T x
  rw [SubgroupFunctor.mem_comap, AutomorphicAction.mem_fixedSubgroup,
    AutomorphicAction.mem_fixedSubgroup, hc.isFixed_iff, comp_inv_hom_hom]

/-- For a compatible action, the base change of a representative of its fixed subgroup,
followed by `E.ψ`, represents the fixed subgroup of the action through `θ`. -/
theorem isRepresentedBy (hc : E.ActionCompatible a) {C : GroupScheme (Spec (CommRingCat.of k))}
    {j : C ⟶ E.G} (hj : a.fixedSubgroup.IsRepresentedBy j) :
    Γ.action.fixedSubgroup.IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap k kbar)).map j ≫ E.ψ.hom) := by
  have h1 := hj.baseChange (algebraBaseMap k kbar)
  rw [← AutomorphicAction.fixedSubgroup_baseChange] at h1
  have h2 := h1.comp_iso E.ψ
  rwa [hc.fixedSubgroup_comap] at h2

/-- For a compatible action, `E.ψ` intertwines the differential of the base-changed action
with the differential of the action through `θ`. -/
theorem targetMapLinear_differential (hc : E.ActionCompatible a) {B : Type r} [CommRing B]
    [Algebra kbar B] (s : Lie.AffinePoints (FiniteOrderAction.rootsGroup kbar Γ.m) B)
    (Y : Additive (lieKernel (extG E.G) B)) :
    Lie.targetMapLinear E.ψ.hom B ((a.baseChange (algebraBaseMap k kbar)).differential
        (s ≫ Γ.rootsIso.inv.hom.hom) Y) =
      Γ.action.differential s (Lie.targetMapLinear E.ψ.hom B Y) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (a.baseChange (algebraBaseMap k kbar)).act
      (Lie.constant _ (s ≫ Γ.rootsIso.inv.hom.hom)) Y.toMul.val ≫ E.ψ.hom.hom.hom =
    Γ.action.act (Lie.constant _ s) (Y.toMul.val ≫ E.ψ.hom.hom.hom)
  rw [hc]
  congr 1
  simp only [Lie.constant, Lie.affineMap_apply, Category.assoc, inv_hom_comp_hom_hom,
    Category.comp_id]

/-- For a compatible action, over an algebra `B` over the algebraic closure, the extension of
`formLie E.ψ X` to `B` is a weight vector of label `n` at a point `s` of `μ_m` for the action
through `θ` exactly when the extension of `X` to `B` is a weight vector of label `n` at the
corresponding point for the action over `k`. -/
theorem differential_formLie_iff (hc : E.ActionCompatible a) (X : RationalLie.Space E.G)
    (n : ZMod Γ.m) {B : Type r} [CommRing B] [Algebra kbar B] [Algebra k B]
    [IsScalarTower k kbar B] (s : Lie.AffinePoints (FiniteOrderAction.rootsGroup kbar Γ.m) B) :
    Γ.action.differential s
        (lieKernelMapLinear (extG Γ.S.G) (Algebra.ofId kbar B) (formLie E.ψ X)) =
        (Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of kbar)
          (ULift.{r} (ZMod Γ.m)) (ULift.up n)) s : B) •
          lieKernelMapLinear (extG Γ.S.G) (Algebra.ofId kbar B) (formLie E.ψ X) ↔
      a.differential (Lie.affineBaseChangeEquiv k kbar (FiniteOrderAction.rootsGroup k Γ.m) B
          (s ≫ Γ.rootsIso.inv.hom.hom)) (lieKernelMapLinear E.G (Algebra.ofId k B) X) =
        (Lie.characterValue (DiagonalizableCharacter.evalCharacter (CommRingCat.of k)
          (ULift.{r} (ZMod Γ.m)) (ULift.up n))
          (Lie.affineBaseChangeEquiv k kbar (FiniteOrderAction.rootsGroup k Γ.m) B
            (s ≫ Γ.rootsIso.inv.hom.hom)) : B) •
          lieKernelMapLinear E.G (Algebra.ofId k B) X := by
  have : IsIso E.ψ.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso E.ψ).hom)
  have hZ : lieKernelMapLinear (extG Γ.S.G) (Algebra.ofId kbar B) (formLie E.ψ X) =
      Lie.targetMapLinear E.ψ.hom B (lieKernelMapLinear (extG E.G) (Algebra.ofId kbar B)
        ((Lie.kernelBaseChangeLinearEquiv k kbar E.G kbar).symm
          (lieKernelMapLinear E.G (Algebra.ofId k kbar) X))) :=
    (lieKernelTargetLinear_map E.ψ.hom (Algebra.ofId kbar B) _).symm
  rw [hZ, ← hc.targetMapLinear_differential, ← map_smul,
    (Lie.targetMapLinear_injective E.ψ.hom B).eq_iff,
    ← (Lie.kernelBaseChangeLinearEquiv k kbar E.G B).injective.eq_iff,
    AutomorphicAction.differential_baseChange, LinearEquiv.map_smul, kernelBaseChange_extend,
    Γ.characterValue_rootsIso]

/-- For a compatible action, the grades of the action over `k` correspond under `formLie E.ψ`
to the grades of the action through `θ`. -/
theorem mem_grade_iff (hc : E.ActionCompatible a) (X : RationalLie.Space E.G) (n : ZMod Γ.m) :
    X ∈ GradedNilpotent.grade a n ↔ formLie E.ψ X ∈ GradedNilpotent.grade Γ.action n := by
  rw [GradedNilpotent.grade, GradedNilpotent.grade, AutomorphicAction.mem_lieWeightSpace,
    AutomorphicAction.mem_lieWeightSpace]
  simp only [Grp.id_hom_hom, Category.comp_id]
  constructor
  · intro hX B _ _ s
    let : Algebra k B := ((algebraMap kbar B).comp (algebraMap k kbar)).toAlgebra
    let : IsScalarTower k kbar B := IsScalarTower.of_algebraMap_eq' rfl
    exact (hc.differential_formLie_iff X n s).mpr (hX B _)
  · intro hZ A _ _ t₀
    let φ : A →ₐ[k] TensorProduct k kbar A := Algebra.TensorProduct.includeRight
    have hφ : Function.Injective φ :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k kbar).injective
    apply Lie.lieKernelMapLinear_injective_of_injective E.G φ hφ
    have hXφ : lieKernelMapLinear E.G φ (lieKernelMapLinear E.G (Algebra.ofId k A) X) =
        lieKernelMapLinear E.G (Algebra.ofId k (TensorProduct k kbar A)) X := by
      apply Additive.toMul.injective
      change lieKernelMap E.G φ (lieKernelMap E.G (Algebra.ofId k A) X.toMul) =
        lieKernelMap E.G (Algebra.ofId k (TensorProduct k kbar A)) X.toMul
      rw [← lieKernelMap_comp,
        show φ.comp (Algebra.ofId k A) = Algebra.ofId k (TensorProduct k kbar A) from
          Subsingleton.elim _ _]
    rw [AutomorphicAction.differential_naturality, LinearMap.map_smulₛₗ, hXφ]
    have key := (hc.differential_formLie_iff X n
      ((Lie.affineBaseChangeEquiv k kbar (FiniteOrderAction.rootsGroup k Γ.m) (TensorProduct k kbar A)).symm
        (Lie.affineMap _ φ t₀) ≫ Γ.rootsIso.hom.hom.hom)).mp (hZ _ _)
    rw [comp_hom_inv_hom, MulEquiv.apply_symm_apply,
      CocharacterDatum.characterValue_affineMap] at key
    exact key

/-- A compatible action whose grades correspond to the grades of the action through `θ`
descends the action through `θ` together with its fixed group. -/
theorem nonempty_action (hc : E.ActionCompatible a)
    (hg : ∀ (X : RationalLie.Space E.G) (n : ZMod Γ.m),
      X ∈ GradedNilpotent.grade a n ↔ formLie E.ψ X ∈ GradedNilpotent.grade Γ.action n) :
    Nonempty E.Action := by
  have : IsAffine E.G.X.left := isAffine_of_isAffineHom E.G.X.hom
  obtain ⟨C, j, hclosed, hsmooth, hrep⟩ :=
    CharacterAction.fixedSubgroup_hasSmoothClosedRepresentative a E.reductive.smooth
  have : IsClosedImmersion j.hom.hom.left := hclosed
  have : IsAffineHom C.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  exact ⟨{
    a := a
    C := C
    j := j
    fixed := hrep
    closed := hclosed
    ψC := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy (hc.isRepresentedBy hrep) Γ.fixed
    square := (SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _).symm
    grade := hg }⟩

end ActionCompatible

/-- An action of `μ_m` on a Frobenius form whose automorphism `θ_ζ` over the algebraic closure
is `θ` transported through `E.ψ` descends the action through `θ` together with its fixed
group. -/
theorem nonempty_action_of_rootTwist (E : Γ.Form)
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k Γ.m) E.G)
    (ha : (rootTwist a Γ.ζ Γ.primitive.pow_eq_one).hom = E.ψ.hom ≫ Γ.θ.asIso.hom ≫ E.ψ.inv) :
    Nonempty E.Action := by
  have hc : E.ActionCompatible a := ActionCompatible.of_rootTwist ha
  exact hc.nonempty_action hc.mem_grade_iff

end Form

end GeometricGrading

end Langlands.Endoscopy.Weighted.Facet
