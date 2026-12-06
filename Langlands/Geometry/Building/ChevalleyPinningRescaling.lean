import Langlands.Geometry.Building.QuasiSplitAdjointTorusLatticeProof
import Langlands.GroupScheme.UnipotentMatrixCriterion.Coordinates
import Langlands.GroupScheme.VectorScalarKernel

/-! # Rescaling the simple-root maps of a pinned Chevalley point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory
open Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme

private local instance scaledVectorAffine (F : Type u) [Field F] :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of F) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of F) 1

namespace VectorGroup

variable {F : Type u} [Field F]
local notation "R" => CommRingCat.of F
local notation "Ga" => groupScheme R 1

private theorem scalarPoint_comp_scalar (c : F) (T : Over (Spec R)) (z : Γ(T.left, ⊤)) :
    scalarPoint R T z ≫ (scalar c).hom.hom = scalarPoint R T (scalarMap T c * z) := by
  apply points_ext
  intro j
  rw [coordinates_scalar, coordinates_scalarPoint, coordinates_scalarPoint]

private local instance scaledVectorLieModule : Module F (Additive (lieKernel Ga F)) :=
  lieKernelModule _

private theorem targetMapLinear_scalar_epsilon (c : F) :
    Lie.targetMapLinear (scalar (n := 1) (c : CommRingCat.of F)) F (standardEpsilon F) =
      @SMul.smul F (Additive (lieKernel Ga F)) (lieKernelSMul Ga) c (standardEpsilon F) := by
  let e := coordinates R 1
  let L := RelativeRoot.vectorLieCoordinates e isNaturalVectorCoordinates (CommAlgCat.of F F)
  apply L.injective
  refine Eq.trans ?_ (L.map_smul (c : CommRingCat.of F) (standardEpsilon F)).symm
  have hε : L (standardEpsilon F) = fun _ => 1 := L.apply_symm_apply _
  rw [hε]
  funext j
  let T := (algSpec R).obj (op (CommAlgCat.of F (DualNumber F)))
  let q := Scheme.ΓSpecIso (CommRingCat.of (DualNumber F))
  change (q.hom ((e T ((standardEpsilon F).toMul.val ≫
    (scalar (n := 1) (c : CommRingCat.of F)).hom.hom)).toAdd j)).snd = c * 1
  rw [coordinates_scalar, standardEpsilon_val_eq_scalarPoint, coordinates_scalarPoint,
    q.hom.hom.map_mul, q.inv_hom_id_apply]
  have hc : q.hom (scalarMap T c) = algebraMap F (DualNumber F) c := by
    rw [UnipotentMatrixCriterion.scalarMap_affine]
    exact q.inv_hom_id_apply _
  rw [hc]
  simp
  rfl

end VectorGroup

namespace SplitPinning

variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] (p : SplitPinning H)

/-- Rescale the simple-root vectors by units of the splitting field. -/
abbrev scaleSimpleRoots (c : p.base.support → Fˣ) : SplitPinning H :=
  { p with pinning := ⟨fun a => (LinearEquiv.smulOfNeZero F F (c a : F) (c a).ne_zero).trans
      (p.pinning.trivialization a)⟩ }

@[simp] theorem scaleSimpleRoots_rootVector (c : p.base.support → Fˣ) (a : p.base.support) :
    (p.scaleSimpleRoots c).pinning.rootVector a = (c a : F) • p.pinning.rootVector a := by
  change (p.pinning.trivialization a ((c a : F) • (1 : F))).val = _
  rw [smul_eq_mul, mul_one, p.pinning.trivialization_apply_val]

variable {p} {c : p.base.support → Fˣ} {a : p.base.support}

/-- The normalized root map for a rescaled root vector is the old map precomposed
with multiplication by the rescaling coefficient. -/
def NormalizedRootParametrization.scaleSimpleRoots (x : p.NormalizedRootParametrization a) :
    (p.scaleSimpleRoots c).NormalizedRootParametrization a where
  hom := (VectorGroup.scalarIso (n := 1) (R := CommRingCat.of F) (c a)).hom ≫ x.hom
  represents := by
    let e := VectorGroup.scalarIso (n := 1) (R := CommRingCat.of F) (c a)
    let : Mono x.hom.hom.hom := x.represents.1
    exact ⟨by rw [Grp.comp_hom_hom]; infer_instance,
      (SubgroupFunctor.range_iso_comp e x.hom).trans x.represents.2⟩
  isClosedSubgroup := x.isClosedSubgroup.iso_comp _
  torus_equivariant T t z := by
    let m := VectorGroup.scalar (n := 1) (R := CommRingCat.of F) (c a : F)
    change (t ≫ p.inclusion.hom.hom) *
      (VectorGroup.scalarPoint (CommRingCat.of F) T z ≫ (m ≫ x.hom).hom.hom) *
      (t ≫ p.inclusion.hom.hom)⁻¹ =
      VectorGroup.scalarPoint (CommRingCat.of F) T
        (VectorGroup.charValue (p.rootDatum.root a) T t * z) ≫ (m ≫ x.hom).hom.hom
    simp only [Grp.comp_hom_hom, ← Category.assoc, m, VectorGroup.scalarPoint_comp_scalar]
    rw [x.torus_equivariant, mul_left_comm (VectorGroup.charValue _ _ _)]
  derivative := by
    rw [p.scaleSimpleRoots_rootVector, Lie.targetMapLinear_comp, LinearMap.comp_apply]
    change Lie.targetMapLinear x.hom F
      (Lie.targetMapLinear (VectorGroup.scalar (n := 1) (R := CommRingCat.of F) (c a : F)) F
        (VectorGroup.standardEpsilon F)) = _
    rw [VectorGroup.targetMapLinear_scalar_epsilon]
    exact ((Lie.targetMapLinear x.hom F).map_smul (c a : F) _).trans
      (congrArg ((c a : F) • ·) x.derivative)

@[simp] theorem NormalizedRootParametrization.scaleSimpleRoots_unitPoint
    (x : p.NormalizedRootParametrization a) :
    (x.scaleSimpleRoots (c := c)).unitPoint = x.toRootParametrization.rationalPoint (c a : F) := by
  change VectorGroup.scalarPoint (CommRingCat.of F) (Over.mk (𝟙 _))
      ((Scheme.ΓSpecIso (CommRingCat.of F)).inv 1) ≫
      ((VectorGroup.scalarIso (n := 1) (R := CommRingCat.of F) (c a)).hom ≫ x.hom).hom.hom = _
  rw [Grp.comp_hom_hom, ← Category.assoc]
  change (VectorGroup.scalarPoint (CommRingCat.of F) (Over.mk (𝟙 _)) _ ≫
    (VectorGroup.scalar (n := 1) (R := CommRingCat.of F) (c a : F)).hom.hom) ≫ x.hom.hom.hom = _
  rw [VectorGroup.scalarPoint_comp_scalar, map_one, mul_one]
  congr 2

end SplitPinning

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

private local instance : IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable (P : GaloisCompatiblePinningData k K G) (c : P.pinning.base.support → Kˣ)
  (hc : ∀ (σ : K ≃ₐ[k] K) (a : P.pinning.base.support),
    (c (P.action σ a) : K) = σ (c a : K))

include hc in
private theorem scaled_rootVectors : SplitPinning.RootVectorsGaloisCompatible k K
    (P.pinning.scaleSimpleRoots c) P.action := by
  intro σ a
  change Lie.baseChangeGaloisEquiv k K G σ
    ((P.pinning.scaleSimpleRoots c).pinning.rootVector a) =
    (P.pinning.scaleSimpleRoots c).pinning.rootVector (P.action σ a)
  rw [P.pinning.scaleSimpleRoots_rootVector, P.pinning.scaleSimpleRoots_rootVector,
    LinearEquiv.map_smulₛₗ, P.rootVectors_compatible σ a]
  exact congrArg (· • P.pinning.pinning.rootVector (P.action σ a)) (hc σ a).symm

/-- A Galois-equivariant rescaling of the simple roots gives a compatible pinning. -/
abbrev scaleSimpleRoots : GaloisCompatiblePinningData k K G where
  pinning := P.pinning.scaleSimpleRoots c
  torus := P.torus
  inclusion := P.inclusion
  torusIso := P.torusIso
  inclusion_eq := P.inclusion_eq
  action := P.action
  action_root := P.action_root
  rootVectors_compatible := scaled_rootVectors P c hc
  rootMaps a := (P.rootMaps a).scaleSimpleRoots
  rootMaps_compatible := SplitPinning.rootMapsGaloisCompatible_of_rootVectors k K
    (P.pinning.scaleSimpleRoots c) P.inclusion P.torusIso P.inclusion_eq P.action P.action_root
    (scaled_rootVectors P c hc) _

end GaloisCompatiblePinningData

end Langlands.GroupScheme

namespace Langlands.Geometry.Building

open QuasiSplitAdjointTorusLattice

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) [FiniteDimensional k K] [IsGalois k K]
  (B : IntegerValuationBuildingData v G) (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "T_K" => (CommGroupScheme.baseChange b).obj P.torus
local notation "j_K" => (GroupScheme.baseChange b).map P.inclusion
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "hS" => B.isMaximalSplitTorus.isSplitSubtorus.1
local notation "order" => (fun x : Kˣ => Multiplicative.toAdd (henselianUnitsOrder v hH K x))
local notation "ω" => henselianSeparableAddValuation v hH K

private local instance : IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private local instance : Mono (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1.mono

omit [FiniteDimensional k K] in
/-- At the unrenormalized prolonged valuation, a pinned simple-root map evaluates by
applying the valuation to its parameter. -/
theorem henselianSplitChevalleyOrigin_simpleValue (a : P.pinning.base.support) (z : K) :
    (henselianSplitChevalleyOrigin hv hH P).val (simpleChar P a)
      ((P.rootMaps a).toRootParametrization.rationalPoint z) = ω z := by
  unfold henselianSplitChevalleyOrigin simpleChar
  rw [P.chevalleyOrigin_value, SplitPinning.chevalleyApartmentOrigin_normalizedRootValue]

set_option maxHeartbeats 1500000 in
/-- Rescale by the inverses of the coordinates of the rational adjoint-torus point.
The resulting pinning has Chevalley point at the specified translate. -/
theorem isChevalleyPoint_of_isAdjointTorusTranslation (w : V B.S)
    (hw : B.IsAdjointTorusTranslation hH P hj w) :
    B.IsChevalleyPoint hv hH ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc) := by
  obtain ⟨c, hc, hval⟩ := hw
  let d : P.pinning.base.support → Kˣ := fun a => (c a)⁻¹
  have hd (σ : K ≃ₐ[k] K) (a : P.pinning.base.support) : (d (P.action σ a) : K) = σ (d a : K) := by
    simp only [d, Units.val_inv_eq_inv_val, hc, map_inv₀]
  let Q := P.scaleSimpleRoots d hd
  let D := henselianChevalleyApartment hv hH P
  let E := henselianChevalleyApartment hv hH Q
  have hadd (x y : Kˣ) : order (x * y) = order x + order y := by
    change Multiplicative.toAdd (henselianUnitsOrder v hH K (x * y)) = _
    rw [map_mul, toAdd_mul]
  have hE : E = D := E.eq_of_isMaximalTorus_of_isSplitTorus P.pinning.isConnectedReductive
    P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hadd D
  let x := henselianSplitChevalleyOrigin hv hH P
  let y : D.Apartment := ⟨(henselianSplitChevalleyOrigin hv hH Q).val,
    hE ▸ (henselianSplitChevalleyOrigin hv hH Q).mem⟩
  let u := descentCocharacterMap k K s hS w
  have hshift : y = (rootAnnihilator j_K).mkQ u +ᵥ x := by
    symm
    apply D.eq_of_value_eq_of_span _ _ (Set.range (simpleChar P))
      (SplitPinning.mem_span_simpleRoots_of_torusIso P.pinning P.torusIso P.inclusion_eq)
    rintro _ ⟨a, rfl⟩
    have hy : y.val (simpleChar P a) (Q.rootMaps a).unitPoint = 0 := by
      change (henselianSplitChevalleyOrigin hv hH Q).val (simpleChar Q a)
        ((Q.rootMaps a).toRootParametrization.rationalPoint 1) = 0
      rw [henselianSplitChevalleyOrigin_simpleValue, AddValuation.map_one]
    refine ⟨(Q.rootMaps a).unitPoint, ?_, fun h => WithTop.zero_ne_top (hy.symm.trans h)⟩
    have hp : (Q.rootMaps a).unitPoint = (P.rootMaps a).toRootParametrization.rationalPoint (d a : K) :=
      (P.rootMaps a).scaleSimpleRoots_unitPoint
    have he : eval T_K (simpleChar P a) u = eval B.S (simpleRestriction B P hj a) w := by
      rw [eval_descentCocharacterMap, ← baseChange_simpleRestriction, eval_splitCocharacterBaseChange]
    have hcval := hval a _ (baseChange_simpleRestriction B P hj a).symm
    have haddv := (ω).map_mul (d a : K) (c a : K)
    have hm : (d a : K) * (c a : K) = 1 := by simp [d, Units.val_inv_eq_inv_val, (c a).ne_zero]
    rw [hm, AddValuation.map_one] at haddv
    calc
      _ = x.val (simpleChar P a) (Q.rootMaps a).unitPoint +
          ((eval T_K (simpleChar P a) u : ℝ) : WithTop ℝ) :=
        KPApartmentData.val_mk_vadd_apply (D := D) u x _ _
      _ = 0 := by
        change (henselianSplitChevalleyOrigin hv hH P).val (simpleChar P a)
          (Q.rootMaps a).unitPoint + _ = 0
        rw [hp, henselianSplitChevalleyOrigin_simpleValue, he, hcval]
        exact haddv.symm
      _ = _ := hy.symm
  have hup : y.val = u +ᵥ x.val :=
    (congrArg (fun z : D.Apartment => z.val) hshift).trans (KPApartmentData.val_mk_vadd u x)
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hpairs : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
    have hrank := rootRankOneFactorization K (baseChanged k K G) P.pinning.isConnectedReductive
      T_K j_K (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, Q, hj, hjc, ?_⟩
  apply KPApartmentData.Apartment.ext
  change B.chevalleyRootFunctionFamily hv hH Q hj =
    w +ᵥ B.chevalleyRootFunctionFamily hv hH P hj
  exact torusFieldRestricted_eq_vadd_of_eq_descent_vadd hS P.isSplitTorus_baseChange hpairs
    x.isValuation y.isValuation w hup

end Langlands.Geometry.Building
