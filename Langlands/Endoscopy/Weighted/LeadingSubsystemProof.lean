import Langlands.Endoscopy.Weighted.LeadingSubsystem
import Langlands.Endoscopy.Weighted.FacetSubsystemPlacement
import Langlands.Endoscopy.Weighted.ToralLieCentralizerProof
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Dynamic.RingWeightLift
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Centralizers in rational toral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard MulAction
open scoped CategoryTheory.MonObj RationalLie GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace Facet.Chart
open Placement

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {j : H ⟶ C.G} {z : RationalLie.Space C.G} {Z : ToralPoint D (SeparableClosure F)}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "GK" => CategoryTheory.Functor.obj BC C.G
local notation "pin" => C.p.toSplitPinning
local notation "inn" => GroupScheme.innerIso GK (GeometricLie.sectionOver K C.g)
attribute [local instance] Facet.affineBaseChange Facet.rootsFinite

/-- Undo the chart conjugation on the base change of the representative. -/
private theorem pinned_centralizer
    (hj : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j)
    {v : Additive (lieKernel (GK) K)} (hv : (GeometricLie.extend K C.G z).val = move C.g v) :
    (Lie.elementCentralizer (GK) v.toMul).IsRepresentedBy ((BC).map j ≫ (inn).inv) := by
  have h := (Lie.elementCentralizer_isRepresentedBy_baseChange («K» := K) z.toMul j hj).comp_iso
    (inn).symm
  have he : Lie.kernelFieldExtension («K» := K) C.G z.toMul = Lie.targetMap (inn).hom K v.toMul := by
    apply (Lie.kernelBaseChangeEquiv F K C.G K).injective
    change Lie.kernelBaseChangeEquiv F K C.G K
      ((Lie.kernelBaseChangeEquiv F K C.G K).symm (lieKernelMap C.G (Algebra.ofId F K) z.toMul)) = _
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Additive.toMul hv
  change SubgroupFunctor.IsRepresentedBy
    ((Lie.elementCentralizer (GK) (Lie.kernelFieldExtension («K» := K) C.G z.toMul)).comap (inn).hom)
    ((BC).map j ≫ (inn).inv) at h
  rw [he, Lie.elementCentralizer_comap_iso] at h
  exact h

private theorem mem_pinned_range (j : H ⟶ C.G) (X : Additive (lieKernel C.G K)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      (move C.g).symm X ∈ LinearMap.range (Lie.targetMapLinear ((BC).map j ≫ (inn).inv) K) := by
  have h (Y : Additive (lieKernel ((BC).obj H) K)) :
      move C.g (Lie.targetMapLinear ((BC).map j ≫ (inn).inv) K Y) =
        Lie.targetMapLinear j K (Lie.kernelBaseChangeLinearEquiv F K H K Y) := by
    rw [move, LinearEquiv.trans_apply, Lie.targetEquiv_apply, ← LinearMap.comp_apply,
      ← Lie.targetMapLinear_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Lie.kernelBaseChangeLinearEquiv_target]
  constructor
  · rintro ⟨Y, rfl⟩
    obtain ⟨W, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F K H K).surjective Y
    exact ⟨W, (move C.g).eq_symm_apply.mpr (h W)⟩
  · rintro ⟨W, hW⟩
    exact ⟨Lie.kernelBaseChangeLinearEquiv F K H K W,
      (h W).symm.trans ((move C.g).eq_symm_apply.mp hW)⟩

private theorem unmove_roots (C : Chart R P) (b : R → K) :
    (move C.g).symm (C.expand (0, b)) = ∑ a, b a • C.raw a := by
  apply (move C.g).symm_apply_eq.mpr
  rw [C.roots, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, move_apply]

private theorem sum_eigenvectors {L V W I : Type*} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W] [Fintype I]
    (e : V ≃ₗ[L] W) (f : Module.End L W) (t : V) (v : I → V) (b eig : I → L)
    (ht : f (e t) = 0) (hv : ∀ a, f (e (v a)) = eig a • e (v a)) :
    f (e (t + ∑ a, b a • v a)) = e (∑ a, (b a * eig a) • v a) := by
  rw [map_add, map_add, ht, zero_add, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, hv, map_smul, mul_smul]

/-- In pinned coordinates, the adjoint differential multiplies each root
coefficient by the corresponding character evaluation. -/
private theorem diagonal {ξ : lieKernel (pin).torus.toGrp K}
    (ht : IsToralTangent ξ (C.L.coordinates Z))
    {d : ℕ} (c : Lie.FiniteCoordinates (GK) d) (X : ToralPoint D K) (b : R → K) :
    Lie.adjointDifferentialFamily c (toralVector (pin) ξ)
      (c.equiv (.of (CommRingCat.of K) K) ((move C.g).symm (C.expand (X,b)))) =
    c.equiv (.of (CommRingCat.of K) K) ((move C.g).symm
      (C.expand (0, fun a => b a * Z (D.datum.root a)))) := by
  obtain ⟨τ, -, he⟩ := C.toral X
  rw [← move_apply] at he
  have hs : C.expand (X,b) = C.expand (X,0) + C.expand (0,b) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hs, he, map_add, LinearEquiv.symm_apply_apply, unmove_roots, unmove_roots]
  refine sum_eigenvectors (L := K) (c.equiv (.of (CommRingCat.of K) K))
    (Lie.adjointDifferentialFamily c (toralVector (pin) ξ)) (toralVector (pin) τ)
    C.raw b (fun a => Z (D.datum.root a)) ?_ ?_
  · exact Lie.adjointDifferentialFamily_targetMap_targetMap c (pin).inclusion τ ξ
  · intro a
    rw [← C.L.coordinates_apply, ht]
    exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c (pin).inclusion (C.mem a) ξ

/-- The geometric tangent calculation does not require a regularity or a
characteristic hypothesis. -/
theorem centralizer_root_support
    (hj : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j)
    (hz : (GeometricLie.extend K C.G z).val = C.expand (Z, 0))
    (hZ : ∀ a : R, Z (D.datum.root a) = 0 ↔ a.val ∈ S)
    (X : ToralPoint D K) (b : R → K) :
    C.expand (X, b) ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      ∀ a : R, a.val ∉ S → b a = 0 := by
  let : LocallyOfFiniteType (GK).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd C.G.X.hom (algebraBaseMap F K))
    infer_instance
  obtain ⟨ξ, ht, he⟩ := C.toral Z
  rw [← move_apply] at he
  have hp := pinned_centralizer hj (hz.trans he)
  let c := Lie.finiteCoordinates (GK)
  let w := (move C.g).symm (C.expand (X,b))
  rw [mem_pinned_range j, Lie.mem_range_targetMapLinear_iff hp]
  refine (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c
    (toralVector (pin) ξ).toMul w.toMul).trans ?_
  change Lie.adjointDifferentialFamily c (toralVector (pin) ξ)
    (c.equiv (.of (CommRingCat.of K) K) ((move C.g).symm (C.expand (X,b)))) = 0 ↔ _
  rw [diagonal ht, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h a ha
    have h0 : b a * Z (D.datum.root a) = 0 := congrArg (fun p => p.2 a) h
    exact (mul_eq_zero.mp h0).resolve_right (mt (hZ a).mp ha)
  · intro h
    refine Prod.ext rfl (funext fun a => ?_)
    by_cases ha : a.val ∈ S
    · exact mul_eq_zero_of_right _ ((hZ a).mpr ha)
    · exact mul_eq_zero_of_left (h a ha) _

private theorem fixes_toral (C : Chart R P) (a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (X : ToralPoint D K) : adjoint C.G K (C.point a) (C.expand (X, 0)) = C.expand (X, 0) := by
  rw [C.adjoint_point_expand]
  exact congrArg (fun b => C.expand (X,b)) (funext fun _ => mul_zero _)

private theorem subsystem_of_toral
    (hw : IsUnit (Nat.card (pin).rootDatum.weylGroup : K)) (hs : S ⊆ R)
    (hz : (GeometricLie.extend K C.G z).val = C.expand (Z, 0))
    (hZ : ∀ a : R, Z (D.datum.root a) = 0 ↔ a.val ∈ S)
    (hc : IsClosedSubgroup j) (hj : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j) :
    C.Subsystem S j := by
  refine ⟨hs, hc, ?_, ?_, centralizer_root_support hj hz hZ⟩
  · obtain ⟨ξ, ht, he⟩ := C.toral Z
    rw [← move_apply] at he
    apply IsConnectedReductive.of_fieldExtension (k := F) («K» := K)
    exact toralLieCentralizer (pin) hw ξ _ ht _ ((hc.baseChange (algebraBaseMap F K)).comp_iso (inn).symm)
      (pinned_centralizer hj (hz.trans he))
  · intro a
    apply SubgroupFunctor.mem_range.mp
    rw [hj.2, Lie.mem_elementCentralizer_adjoint_iff]
    change adjoint C.G K (C.point a) (GeometricLie.extend K C.G z).val =
      (GeometricLie.extend K C.G z).val
    rw [hz, C.fixes_toral]

/-- The unique preimage of a rational vector with the indicated support is
fixed by the Galois action, hence descends to the base field. -/
theorem Subsystem.rational_lift (h : C.Subsystem S j) (f : C.Coordinates)
    (y : RationalLie.Space C.G) : (∀ a : R, a.val ∉ S → (f.coords y).2 a = 0) ↔
      ∃! b : RationalLie.Space H, Lie.targetMapLinear j F b = y := by
  let : Mono j.hom.hom := h.closed.mono_overHom
  let : Smooth H.X.hom := h.reductive.smooth
  have he := h.lie (B.geometricPoint (f.coords y).1) (fun a => ((f.coords y).2 a).val)
  rw [f.spec] at he
  constructor
  · intro hy
    obtain ⟨Y,hY⟩ := he.mpr fun a ha => congrArg Subtype.val (hy a ha)
    have hfix : Y ∈ Lie.coefficientFixedLie F K H := by
      intro σ
      apply Lie.targetMapLinear_injective j K
      rw [lieKernelHomLinear_map, hY]
      exact (GeometricLie.extend K C.G y).property σ
    obtain ⟨b, hb⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K H ⟨Y,hfix⟩
    have hby : Lie.targetMapLinear j F b = y := by
      apply Lie.lieKernelMapLinear_base_injective F K C.G
      rw [← lieKernelHomLinear_map, hb]
      exact hY
    exact ⟨b, hby, fun b' hb' => Lie.targetMapLinear_injective j F (hb'.trans hby.symm)⟩
  · rintro ⟨b, hb, -⟩ a ha
    apply Subtype.ext
    exact he.mp ⟨lieKernelMapLinear H (Algebra.ofId F K) b,
      (lieKernelHomLinear_map j (Algebra.ofId F K) b).trans
        (congrArg (lieKernelMapLinear C.G (Algebra.ofId F K)) hb)⟩ a ha

/-- The stabilizer of a regular toral coordinate lies in the chart torus.
Only the roots of this chart occur in the discriminant. -/
theorem regular_fixed_in_chart_torus (C : Chart R P)
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {X : ToralPoint D K} (hX : ∀ a : R, X (D.datum.root a) ≠ 0)
    {g : GeometricLie.Points K C.G} (hg : adjoint C.G K g (C.expand (X, 0)) = C.expand (X, 0)) :
    ∃ a, C.point a = g := by
  obtain ⟨ξ, ht, he⟩ := C.toral X
  let p := C.p.toSplitPinning
  have hu : IsUnit (C.L.coordinates X (rootDiscriminant K p.rootDatum).val) := by
    let := Fintype.ofFinite p.rootIndex
    change IsUnit (C.L.coordinates X (∏ a, toralLinear K (p.rootDatum.root a)))
    rw [map_prod]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    rw [← C.L.root, C.L.coordinates_apply]
    exact hX _
  let e := Lie.affineBaseChangeEquiv F K C.G K
  let g' := e.symm (C.g⁻¹ * g * C.g)
  have hg' : adjoint ((BC).obj C.G) K g' (toralVector p ξ) = toralVector p ξ := by
    apply (Lie.kernelBaseChangeLinearEquiv F K C.G K).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, show e g' = C.g⁻¹ * g * C.g from
      e.apply_symm_apply _, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      ← he, hg, he, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply]
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp
    (GeometricLie.mem_range_of_toralVector_fixed p hw ht hu hg')
  refine ⟨a, ?_⟩
  change C.g * e (a ≫ p.inclusion.hom.hom) * C.g⁻¹ = g
  rw [ha, show e g' = C.g⁻¹ * g * C.g from e.apply_symm_apply _]
  group

private theorem stabilizer_le_toral (hw : IsUnit (Nat.card (pin).rootDatum.weylGroup : K))
    (hz : (GeometricLie.extend K C.G z).val = C.expand (Z, 0))
    {y : RationalLie.Space C.G} {X : ToralPoint D K}
    (hy : (GeometricLie.extend K C.G y).val = C.expand (X, 0))
    (hX : ∀ a : R, X (D.datum.root a) ≠ 0) :
    stabilizer (rationalPoints C.G) y ≤ stabilizer (rationalPoints C.G) z := by
  intro g hg
  let g' := GaloisPoint.extend F K C.G (AffineWeil.sectionsCoeffEquiv F C.G g)
  have hfix : adjoint C.G K g' (C.expand (X, 0)) = C.expand (X, 0) := by
    rw [← hy]
    exact (GeometricLie.extend_smul K C.G g y).symm.trans
      (congrArg (fun v => (GeometricLie.extend K C.G v).val) (mem_stabilizer_iff.mp hg))
  obtain ⟨a, ha⟩ := C.regular_fixed_in_chart_torus hw hX hfix
  apply mem_stabilizer_iff.mpr
  apply Lie.lieKernelMapLinear_base_injective F K C.G
  change (GeometricLie.extend K C.G (g • z)).val = (GeometricLie.extend K C.G z).val
  rw [GeometricLie.extend_smul]
  change adjoint C.G K g' (GeometricLie.extend K C.G z).val = _
  rw [← ha, hz, C.fixes_toral]

private theorem map_stabilizer_of_le
    (hj : (Lie.elementCentralizer C.G z.toMul).IsRepresentedBy j) (b : RationalLie.Space H)
    (hle : stabilizer (rationalPoints C.G) (z + Lie.targetMapLinear j F b) ≤
      stabilizer (rationalPoints C.G) z) :
    stabilizer (rationalPoints C.G) (z + Lie.targetMapLinear j F b) =
      (stabilizer (rationalPoints H) b).map (rationalPoints.map j) := by
  let : Mono j.hom.hom := hj.1
  have hi (g : rationalPoints H) : rationalPoints.map j g ∈
      stabilizer (rationalPoints C.G) (z + Lie.targetMapLinear j F b) ↔
        g ∈ stabilizer (rationalPoints H) b := by
    have hz : rationalPoints.map j g ∈ stabilizer (rationalPoints C.G) z := by
      rw [RationalLie.stabilizer_eq_elementCentralizer, ← hj.2]
      exact SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
    have hadd (u v : RationalLie.Space C.G) : rationalPoints.map j g • (u + v) =
        rationalPoints.map j g • u + rationalPoints.map j g • v :=
      map_add (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map j g))) u v
    rw [mem_stabilizer_iff, hadd, mem_stabilizer_iff.mp hz, add_right_inj,
      ← GeometricLie.target_smul, (Lie.targetMapLinear_injective j F).eq_iff, mem_stabilizer_iff]
  ext g
  constructor
  · intro hg
    have h := hle hg
    rw [RationalLie.stabilizer_eq_elementCentralizer, ← hj.2] at h
    obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp h
    have he : rationalPoints.map j a = g := ha
    exact Subgroup.mem_map.mpr ⟨a, (hi a).mp (he.symm ▸ hg), he⟩
  · intro hg
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
    exact (hi a).mpr ha

private theorem extend_toral (f : C.Coordinates) {Z₀ : ToralPoint D B.tameField}
    (hz : f.coords z = (Z₀, 0)) :
    (GeometricLie.extend K C.G z).val = C.expand (B.geometricPoint Z₀, 0) := by
  rw [← f.spec, hz]
  rfl

end Facet.Chart

open Facet.Chart in
/-- The leading centralizer has the indicated root support, with unique
rational lifts and the stated stabilizer for regular toral sums. -/
theorem leadingSubsystem : LeadingSubsystemStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C f hw hs z Z₀ hz hZ H _ j hc hj
  have hz' := extend_toral f hz
  have hZ' (a : R) : B.geometricPoint Z₀ (D.datum.root a) = 0 ↔ a.val ∈ S := by
    refine Iff.trans ?_ (hZ a a.property)
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have h := subsystem_of_toral hw hs hz' hZ' hc hj
  refine ⟨h, h.rational_lift f, ?_⟩
  intro b X₀ hb hreg
  have hsum : f.coords (z + Lie.targetMapLinear j F b) = (Z₀ + X₀, 0) := by
    rw [map_add, hz, hb, Prod.mk_add_mk, zero_add]
  exact map_stabilizer_of_le hj b (stabilizer_le_toral hw hz' (extend_toral f hsum)
    (fun a ha => hreg a a.property (Subtype.ext ha)))

end Langlands.Endoscopy.Weighted
