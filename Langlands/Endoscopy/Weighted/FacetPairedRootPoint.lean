import Langlands.Endoscopy.Weighted.FacetPairedOrigin
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationProof

/-! # Simultaneous lifting of root parameters at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Opposite
open Langlands.GroupScheme LocalSplitCell SplitExistence SplitExistence.ChevalleyData
open LocalGalois.Separable IsLocalRing Matrix
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section RootMatrix

variable {E : Type u} [Field E] {G : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {H : ChevalleyData p.rootDatum p.base} (M : H.ChevGroup E)

local notation "Zs" => Functor.obj (algSpec (CommRingCat.of E)) (op (CommAlgCat.of E E))
private local instance : IsAffineHom (Ga E).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of E) 1

/-- A root parameter and its derivative use exactly the same scalar in the
Chevalley representation, even for an arbitrary choice of parametrization. -/
private theorem matrix_parameter (a : p.rootIndex) {w : Ga E ⟶ G}
    (hw : VectorGroup.IsTorusEquivariant p.inclusion w (p.rootDatum.root a)) (v : E) :
    ∃ c : E, pinnedLieMatrix (p := p) M (v • Lie.targetMapLinear w E (gaEpsilon E)) =
      c • H.eF (F := E) a ∧ ∀ t : E,
        modelMatrix (p := p) M (simpleRootPoint w (t * v)) = H.x a (t * c) := by
  let z := p.chevalleyRootParametrization M a
  obtain ⟨s, rfl⟩ := exists_eq_scaleHom_comp_of_factor (p := p) (p.rootDatum.ne_zero a)
    z.represents z.torus_equivariant hw
  refine ⟨v * s, ?_, fun t => ?_⟩
  · rw [targetMap_scaleHom_comp_gaEpsilon, gaEpsilon_eq_standardEpsilon,
      smul_smul, map_smul, pinnedLieMatrix_derivative]
  · have hs : baseScalar Zs s = affSecEquiv E (CommAlgCat.of E E) s := by
      change (Spec.map (CommRingCat.ofHom (algebraMap E E))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of E)).inv s) = _
      rw [LocalWeylNormalization.specMap_appTop_inv]
      rfl
    rw [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
    change modelMatrix (p := p) M (rootPoint (scaleHom s ≫ z.hom) Zs _) = _
    rw [rootPoint_scaleHom, modelMatrix_rootPoint, hs, map_mul, RingEquiv.symm_apply_apply]
    have he := (affSecEquiv E (CommAlgCat.of E E)).symm_apply_apply (t * v)
    change H.x a (s * (affSecEquiv E (CommAlgCat.of E E)).symm
      (affSecEquiv E (CommAlgCat.of E E) (t * v))) = _
    rw [he, mul_comm s, mul_assoc]

end RootMatrix

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {w : Words W} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "Ω" => AlgebraicClosure k
local notation "O" => sepClosureIntegers F
local notation "ι" => algebraMap O K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "extS" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k Ω)) G
attribute [local instance] originAffineExtension

local instance pairedGaAffine {E : Type*} [Field E] : IsAffineHom (Ga E).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of E) 1

/-- If a common matrix remains nonzero after reduction, one unit entry
recovers the scalar of any common multiple. -/
private theorem recover_parameter {n : ℕ} {x : Matrix (Fin n) (Fin n) K}
    {z : Matrix (Fin n) (Fin n) Ω} {c : K} {d : Ω} (h : CommonMatrix B x z)
    (g : CommonMatrix B (c • x) (d • z)) (hne : d • z ≠ 0) :
    ∃ t : O, ι t = c ∧ B.integerResidue t = d := by
  obtain ⟨m, rfl, rfl⟩ := h
  obtain ⟨l, hl, hl'⟩ := g
  obtain ⟨a, b, hab⟩ : ∃ a b, B.integerResidue (m a b) ≠ 0 := by
    by_contra! he
    apply hne
    rw [show m.map B.integerResidue = 0 from Matrix.ext he, smul_zero]
  have hu : IsUnit (m a b) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro ht
    apply hab
    change B.extensionIntegersResidue (residue O (m a b)) = 0
    rw [ht, map_zero]
  obtain ⟨v, hv⟩ := hu
  have hc : ι (l a b) = c * ι (m a b) := congrFun (congrFun hl a) b
  have hd : B.integerResidue (l a b) = d * B.integerResidue (m a b) :=
    congrFun (congrFun hl' a) b
  refine ⟨l a b * ↑v⁻¹, ?_, ?_⟩
  · rw [map_mul, hc, mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, mul_one]
  · rw [map_mul, hd, mul_assoc, ← map_mul, ← hv, Units.mul_inv, map_one, mul_one]

/-- A parametrization of each split root group together with the parameter
whose scaled tangent is the specified root vector. -/
structure SplitChart.RootParameters (S : SplitChart R k) where
  y : R → (Ga Ω ⟶ extS S.G)
  z : R → Ω
  equivariant (a : R) : VectorGroup.IsTorusEquivariant S.p.toSplitPinning.inclusion (y a)
    (S.L.weight (D.datum.root a))
  tangent (a : R) : z a • Lie.targetMapLinear (y a) Ω (gaEpsilon Ω) = S.raw a

namespace OriginMatrices

variable {C : Chart R P} {S : SplitChart R k} (T : OriginMatrices C S)

/-- A single set of split parameters can be used for both ground fields. -/
theorem split_parameters (T : OriginMatrices C S) : Nonempty S.RootParameters := by
  have h (a : R) : ∃ (y : Ga Ω ⟶ extS S.G) (z : Ω),
      VectorGroup.IsTorusEquivariant S.p.toSplitPinning.inclusion y (S.L.weight (D.datum.root a)) ∧
      z • Lie.targetMapLinear y Ω (gaEpsilon Ω) = S.raw a := by
    let j := S.L.index.symm a
    have he : S.L.weight (D.datum.root a) = S.p.toSplitPinning.rootDatum.root j := by
      rw [← S.L.root, Equiv.apply_symm_apply]
    have hmem := S.mem a
    rw [he] at hmem
    obtain ⟨c, -, hc⟩ := pinnedLieMatrix_root (p := C.residuePin S) T.special j _ hmem (S.nonzero a)
    let y := (C.residuePin S).chevalleyRootParametrization T.special j
    refine ⟨y.hom, c, by rw [he]; exact y.torus_equivariant, ?_⟩
    apply pinnedLieMatrix_injective (p := C.residuePin S) T.special
    rw [gaEpsilon_eq_standardEpsilon, map_smul, pinnedLieMatrix_derivative, hc]
  choose y z hy hz using h
  exact ⟨⟨y, z, hy, hz⟩⟩

/-- Simultaneous lift at any integral multiple of a normalized root parameter. -/
theorem lift_root_point (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hS : S.NormalizedBy w) {U : C.OriginModel S} (hu : T.LiftsPoints U)
    (p : S.RootParameters) (a : R) {x : Ga K ⟶ extG C.G} {v : K}
    (hx : VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion x (C.L.weight (D.datum.root a)))
    (he : v • Lie.targetMapLinear x K (gaEpsilon K) = C.raw a) (t : O) :
    ∃ d, U.genericSection d = C.pinningToChart (simpleRootPoint x (ι t * v)) ∧
      U.reduce d = Lie.affineBaseChangeEquiv k Ω S.G Ω
        (simpleRootPoint (p.y a) (B.integerResidue t * p.z a)) := by
  let j := C.L.index.symm a
  let j' := S.L.index.symm a
  have hj : C.L.index j = a := C.L.index.apply_symm_apply _
  have hj' : S.L.index j' = a := S.L.index.apply_symm_apply _
  have ex : VectorGroup.IsTorusEquivariant C.p.toSplitPinning.inclusion x
      (C.p.toSplitPinning.rootDatum.root j) := by rw [← C.L.root, hj]; exact hx
  have ey : VectorGroup.IsTorusEquivariant S.p.toSplitPinning.inclusion (p.y a)
      (S.p.toSplitPinning.rootDatum.root j') := by rw [← S.L.root, hj']; exact p.equivariant a
  obtain ⟨c, hc, ec⟩ := matrix_parameter (p := C.originPin) T.generic j ex v
  obtain ⟨d, hd, ed⟩ := matrix_parameter (p := C.residuePin S) T.special j' ey (p.z a)
  rw [he, ← T.X_root] at hc
  rw [p.tangent, ← T.Z_root] at hd
  obtain ⟨m, hm, hm'⟩ := T.firstPower j j' (hj.trans hj'.symm)
  have hr₀ := T.common_root hp hr hC hS a
  rw [hc, hd] at hr₀
  have hn : T.Z (S.root a) ≠ 0 := by
    apply (map_ne_zero_iff _ T.Z_injective).mpr
    exact (map_ne_zero_iff _ (Lie.kernelBaseChangeLinearEquiv k Ω S.G Ω).injective).mpr (S.nonzero a)
  obtain ⟨u, eu, eu'⟩ := recover_parameter (B := B) ⟨m, hm.symm, hm'.symm⟩ hr₀ (hd ▸ hn)
  refine hu _ _ (T.common.left.x j (t * u)) ?_ ?_
  · refine (ec _).trans (Eq.trans ?_ (T.common.left.x_map ι j (t * u)).symm)
    rw [map_mul, eu]
  · refine (ed _).trans (Eq.trans ?_
      (T.common.map_x B.integerResidue (hj.trans hj'.symm) (t * u)).symm)
    rw [map_mul, eu']

end OriginMatrices
end Langlands.Endoscopy.Weighted.Facet
