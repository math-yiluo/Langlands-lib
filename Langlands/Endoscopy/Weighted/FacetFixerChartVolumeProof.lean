import Langlands.Endoscopy.Weighted.FacetCorootFiltration
import Langlands.Endoscopy.Weighted.FacetFixerJacobianReduction
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.GroupScheme.Dynamic.SplitContractingSubgroup

/-! # Coroot coordinates and the Haar volume at the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {N : ℕ} {W : Words I} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "V" => Additive (lieKernel C.G (SeparableClosure F))

variable {w : D.X →ₗ[ℤ] ℤ}

variable {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {g : rationalPoints C.G} {t : Transport R k}

local notation "extL" => lieKernelMapLinear C.G (Algebra.ofId F K)
local notation "base" => Spec (CommRingCat.of F)

open scoped TensorProduct
open GroupScheme.Dynamic.RationalCoordinates GroupScheme.Corepresented
open RationalDisplacement UnipotentPushforward
open MeasureTheory Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

variable [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]

variable {n : ℕ} {d : Fin n → ℕ} {y : Fin n → coordAlgebra C.G ν}
  (hy : Function.Bijective (MvPolynomial.aeval y :
    MvPolynomial (Fin n) (CommRingCat.of F) →ₐ[CommRingCat.of F] coordAlgebra C.G ν))
  (hd : ∀ j, 0 < d j)
  (hhom : ∀ j, y j ∈ CommutativeAlgebra.GradedLine.homog
    (isGrading_unipCoaction (Dynamic.Affine.cocharacter ν)) (d j))

local notation "E" => (Fin n → F)
local notation "ℓ" => unipotentLieEquiv C.G ν hy
local notation "uPt" x => ((Equiv.symm (pointEquiv C.G ν hy) x : rationalPoints C.G)⁻¹)

include hd hhom in
/-- Descend the vector, then read it in the linear coordinates of the radical. -/
theorem exists_map (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hw : C.InApartment ν w) :
    ∃ Φ : E → E, ∀ x, extL (ℓ (Φ x)).val = vector C (uPt x) := by
  apply Classical.axiomOfChoice (β := fun _ : E => E)
    (r := fun x z => extL (ℓ z).val = vector C (uPt x))
  intro x
  obtain ⟨Z, hZ⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K C.G
    ⟨vector C (uPt x), fixed_vector ht (uPt x)⟩
  change extL Z = vector C (uPt x) at hZ
  have hm : Z ∈ radical ν := (spread_iff (C := C) (S := C.radicalLie ν)).mp
    (hZ.symm ▸ vector_mem hy hd hhom hp hr hw x)
  refine ⟨(ℓ).symm ⟨Z, hm⟩, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact hZ

omit [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] in
include hd hhom in
/-- Continuity can be checked after contraction to the base field. The linear map
`M` absorbs scalars when writing the geometric Levi element as a sum of multiples
of rational ones. -/
theorem continuous_contracted (p : K →ₗ[F] F) {Y : V}
    (hY : Y ∈ spread C ((Dynamic.centralizer ν).lie F)) (M : Module.End K V) :
    Continuous fun x : E => contract C p (M (C.geometricAdjoint (uPt x) Y - Y)) := by
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  unfold spread at hY
  induction hY using Submodule.span_induction generalizing M with
  | mem Z hZ =>
    obtain ⟨Z, hZ, rfl⟩ := hZ
    let L : E →ₗ[F] RationalLie.Space C.G :=
      { toFun := fun z => contract C p (M (extL (ℓ z).val))
        map_add' := by
          intro a b
          rw [map_add, Submodule.coe_add, map_add, map_add, map_add]
        map_smul' := by
          intro c a
          rw [LinearEquiv.map_smul, Submodule.coe_smul, LinearMap.map_smulₛₗ,
            LinearMap.map_smul]
          exact contract_smul C p c _ }
    have h : Continuous L := IsModuleTopology.continuous_of_linearMap L
    refine (h.comp (continuous_commVector hZ hy)).congr ?_
    intro x
    change contract C p (M (extL (ℓ (commVector hZ y ((pointEquiv C.G ν hy).symm x))).val)) = _
    have e : extL ((uPt x) • Z) = C.geometricAdjoint (uPt x) (extL Z) := C.extend_smul _ _
    rw [unipotentLieEquiv_commVector hZ hy hd hhom, map_sub, e]
  | zero =>
    simp only [map_zero, sub_zero]
    exact continuous_const
  | add X Y _ _ hX hY =>
    refine ((hX M).add (hY M)).congr ?_
    intro x
    rw [Pi.add_apply, map_add, add_sub_add_comm, map_add, map_add]
  | smul c Y _ ih =>
    refine (ih (c • M)).congr ?_
    intro x
    rw [map_smul, ← smul_sub, map_smul, LinearMap.smul_apply]

variable {Φ : (Fin n → F) → (Fin n → F)}

include hd hhom in
theorem continuous_map (hw : C.InApartment ν w)
    (he : ∀ x, extL (ℓ (Φ x)).val = vector C (uPt x)) : Continuous Φ := by
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  obtain ⟨p, hp⟩ := retraction F
  have h : Continuous fun x => contract C p (vector C (uPt x)) := by
    simp only [vector, Finset.smul_sum, map_sum]
    exact continuous_finsetSum _ fun a _ => continuous_contracted hy hd hhom p
      (toral_spread hw (toralCoroot K a)) ((2 : K)⁻¹ • part C (some a))
  have hc : Continuous fun x => (ℓ (Φ x)).val := by
    refine h.congr fun x => ?_
    rw [← he x, ← one_smul K (extL _), contract_ext, hp, one_smul]
  have hl : Continuous fun x => ℓ (Φ x) := continuous_induced_rng.mpr hc
  let e := continuousEquivOfSubmodule (radical ν) (ℓ)
  refine (e.symm.continuous.comp hl).congr fun x => ?_
  exact (ℓ).symm_apply_apply _

include hd hhom in
theorem triangular (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.InApartment ν w) (he : ∀ x, extL (ℓ (Φ x)).val = vector C (uPt x))
    (i : ℕ) (x z : E) (hz : z ∈ coordFiltration F d i) :
    Φ (x + z) - Φ x - z ∈ coordFiltration F d (i + 1) := by
  have hm : (ℓ (Φ (x + z) - Φ x - z)).val ∈ stepSpace hy d (i + 1) := by
    apply (spread_iff (C := C)).mp
    rw [map_sub, map_sub, Submodule.coe_sub, Submodule.coe_sub, map_sub, map_sub, he, he]
    exact vector_step hy hd hhom hp hr hw x z i hz
  obtain ⟨a, ha, ea⟩ := hm
  have e : a = Φ (x + z) - Φ x - z := (ℓ).injective (Subtype.ext ea)
  exact e ▸ ha

include hd hhom in
/-- Haar measure in the original linear coordinates is unchanged by the new ones. -/
theorem map_eq (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.InApartment ν w) (he : ∀ x, extL (ℓ (Φ x)).val = vector C (uPt x))
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure] : vol.map Φ = vol := by
  refine Eq.trans (unipotentBijection vol (coordFiltration F d) (Finset.univ.sup d) ?_ ?_ ?_
    LinearMap.id (fun _ _ h => h) (fun _ _ h => h) Φ (continuous_map hy hd hhom hw he).measurable
    (triangular hy hd hhom hp hr hw he)).2 ?_
  · ext z
    simp only [Submodule.mem_top, iff_true, mem_coordFiltration]
    intro j hj
    exact absurd hj (Nat.not_le.2 (hd j))
  · ext z
    simp only [Submodule.mem_bot, mem_coordFiltration]
    refine ⟨fun hz => funext fun j => hz j (Finset.le_sup (Finset.mem_univ j)), ?_⟩
    rintro rfl j _
    rfl
  · intro i i' hii' z hz j hj
    exact hz j (hj.trans hii')
  · rw [LinearMap.det_id, map_one, inv_one, ENNReal.ofReal_one, one_smul]

variable {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffine U.X.left]
  [LocallyOfFiniteType U.X.hom] {u : U ⟶ C.G}

omit [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom] [IsAffine U.X.left]
  [LocallyOfFiniteType U.X.hom] in
/-- Characters vanish on the dynamic unipotent subgroup. -/
theorem height_zero (hu : (Dynamic.unipotent ν).IsRepresentedBy u) (b : rationalPoints U) :
    valuationHeight C.G (rationalPoints.map u b) = 0 := by
  have hU := Dynamic.isUnipotent_of_isRepresentedBy_unipotent ν hu
    (Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent ν hu)
  rw [_root_.Langlands.Endoscopy.Weighted.valuationHeight_map]
  refine AddMonoidHom.ext fun χ => ?_
  have h1 : u ≫ χ.toMul = (1 : U ⟶ (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp) := by
    rw [hU.hom_eq_zero_of_isSplitTorus isSplitTorus_gm (u ≫ χ.toMul),
      hU.hom_eq_zero_of_isSplitTorus isSplitTorus_gm
        (1 : U ⟶ (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp)]
  have h2 : characterRestrict u χ = 0 := congrArg Additive.ofMul h1
  rw [AddMonoidHom.comp_apply, h2, map_zero, AddMonoidHom.zero_apply]

omit [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom] in
include hd hhom in
/-- In the homogeneous chart the fixer is the inverse image of the lattice under
coroot displacement. -/
theorem fixer_iff (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (f : C.Coordinates) (hC : C.NormalizedBy W) (hw : C.InApartment ν w)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u)
    (he : ∀ x, extL (ℓ (Φ x)).val = vector C (uPt x)) (b : rationalPoints U) :
    C.Fixes v (rationalPoints.map u b) ↔
      (ℓ (Φ (pointEquiv C.G ν hy (hu.pointsEquiv _ b)))).val ∈ f.lattice v 0 := by
  let x := pointEquiv C.G ν hy (hu.pointsEquiv _ b)
  have ex : (uPt x) = (rationalPoints.map u b)⁻¹ := by
    dsimp only [x]
    rw [Equiv.symm_apply_apply]
    rfl
  have hg : (uPt x) ∈ (Dynamic.unipotent ν).carrier (Over.mk (𝟙 _)) :=
    Subgroup.inv_mem _ ((pointEquiv C.G ν hy).symm x).property
  have hz : valuationHeight C.G (uPt x) = 0 := by
    rw [ex, valuationHeight_inv, height_zero hu, neg_zero]
  have hs : C.Fixes v (rationalPoints.map u b) ↔ C.Fixes v (uPt x) := by
    rw [ex, ← mem_fixer, ← mem_fixer, inv_mem_iff]
  rw [hs, bound_vector_iff hp hr hC hw hg hz
    (fun H => positive_of_mem hw (displacement_mem hy hd hhom hw x H)), ← he x]
  exact f.splitBound_iff v 0 _

omit [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom] in
include hd hhom in
/-- Transport the additive Haar measure to the homogeneous coordinates, apply
triangularity and use the pointwise fixer criterion. -/
theorem chart_volume (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (f : C.Coordinates) (ht : C.Realizes t) (hC : C.NormalizedBy W) (hw : C.InApartment ν w)
    (hu : (Dynamic.unipotent ν).IsRepresentedBy u)
    (dN : Measure (radical ν)) [dN.IsAddHaarMeasure] :
    dN (radicalChart ν u hu hy '' {b | C.Fixes v (rationalPoints.map u b)}) =
      dN {z | z.val ∈ f.lattice v 0} := by
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  have : BorelSpace (RationalLie.Space C.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (RationalLie.Space C.G)
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  obtain ⟨Ψ, hΨ⟩ := exists_map hy hd hhom hp hr ht hw
  let e := continuousEquivOfSubmodule (radical ν) (ℓ)
  let L : Set (radical ν) := {z | z.val ∈ f.lattice v 0}
  let S : Set E := e ⁻¹' L
  have hS : MeasurableSet S := by
    have ho : IsOpen L := (latticeTopology f v 0).1.preimage continuous_subtype_val
    exact (ho.preimage e.continuous).measurableSet
  have hK : radicalChart ν u hu hy '' {b | C.Fixes v (rationalPoints.map u b)} =
      e.symm ⁻¹' (Ψ ⁻¹' S) := by
    let q : rationalPoints U ≃ E :=
      (hu.pointsEquiv (Over.mk (𝟙 _))).toEquiv.trans (pointEquiv C.G ν hy)
    have hfix : ∀ b, C.Fixes v (rationalPoints.map u b) ↔ Ψ (q b) ∈ S :=
      fixer_iff hy hd hhom hp hr f hC hw hu hΨ
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      change Ψ (e.symm (e (q b))) ∈ S
      rw [e.symm_apply_apply]
      exact (hfix b).mp hb
    · intro hz
      refine ⟨q.symm (e.symm z), (hfix _).mpr ?_, ?_⟩
      · rw [q.apply_symm_apply]
        exact hz
      · change e (q (q.symm (e.symm z))) = z
        rw [q.apply_symm_apply, e.apply_symm_apply]
  let vol := dN.map e.symm
  have : vol.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map dN
  have hm (T : Set E) : vol T = dN (e.symm ⁻¹' T) :=
    MeasurableEquiv.map_apply e.symm.toHomeomorph.toMeasurableEquiv T
  have hs : e.symm ⁻¹' S = L := by
    ext z
    change e (e.symm z) ∈ L ↔ _
    rw [e.apply_symm_apply]
  rw [hK, ← hm, ← Measure.map_apply (continuous_map hy hd hhom hw hΨ).measurable hS,
    map_eq hy hd hhom hp hr hw hΨ, hm, hs]

end Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

namespace Langlands.Endoscopy.Weighted.Facet

open GroupScheme.Dynamic.RationalCoordinates MeasureTheory RationalDisplacement
attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u

/-- The full fixer and the depth-zero lattice have equal volume in the radical chart. -/
theorem fixerChartVolume : FixerChartVolumeStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P W t v N hp hr _ C f ht hC ν _ w hw U _ _ u hu
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates C.G ν
  refine ⟨n, d, y, hd, hhom, hy, fun dN hN => ?_⟩
  have h := Chart.CorootTest.chart_volume (v := v) hy hd hhom hp hr f ht hC hw hu
  exact @h dN hN

/-- Jacobian of the radical displacement for measures normalized by the full fixer
and by the depth-zero lattice. -/
theorem fixerJacobian : FixerJacobianStatement.{i,x,y,r,u} :=
  fixerJacobian_of_chartVolume fixerChartVolume

end Langlands.Endoscopy.Weighted.Facet
