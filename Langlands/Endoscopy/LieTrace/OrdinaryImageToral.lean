import Langlands.Endoscopy.LieTrace.OrdinaryRowCoordinates
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoDifferential
import Langlands.Endoscopy.LieKernel.RelativeChartTransport

/-! # Admissible images in ordinary toral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- The differential of a conjugating isomorphism takes the pinned coordinate to
    the geometric chart point exactly when the inverse conjugator diagonalizes the vector. -/
theorem RegularChart.geometricPoint_iff {x : Space G} (X : RegularChart x)
    {p : GaloisPinningData F K G} {g : affinePoints G (CommAlgCat.of F K)}
    {e : p.toSplitPinning.torus ≅ (CBC).obj X.T} (he : IsConjugatingIso p X.i g e)
    (v : lieKernel p.toSplitPinning.torus.toGrp K) :
    targetMap (CommGroupScheme.groupHom e.hom) K v = X.geometricPoint K ↔
    adjoint G K g⁻¹ (lieKernelMapLinear G (Algebra.ofId F K) x) =
      kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning v) := by
  have := p.toSplitPinning.isSplitTorus.isAffineHom
  have : IsAffineHom X.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus X.maximal
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension p.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : IsClosedImmersion ((BC).map X.i).hom.hom.left :=
    ((maximalTorusBaseChange F K G _ _ X.maximal.1 X.maximal.2.1).mp X.maximal).2.1
  have : Mono ((BC).map X.i).hom.hom := Over.mono_of_mono_left _
  have hx : targetMapLinear ((BC).map X.i) K (Additive.ofMul (X.geometricPoint K)) =
      (kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x) := by
    have h := baseChange_targetMapLinear (K := K) X.i (Additive.ofMul X.t)
    have hp : targetMapLinear X.i F (Additive.ofMul X.t) = x := congrArg Additive.ofMul X.point
    rw [hp] at h
    exact h.symm
  let L := (kernelBaseChangeLinearEquiv F K G K) ∘ (targetMapLinear ((BC).map X.i) K)
  have hL : Function.Injective L := (kernelBaseChangeLinearEquiv F K G K).injective.comp
    (targetMapLinear_injective ((BC).map X.i) K)
  have hx' : L (Additive.ofMul (X.geometricPoint K)) = lieKernelMapLinear G (Algebra.ofId F K) x :=
    (congrArg (kernelBaseChangeLinearEquiv F K G K) hx).trans (LinearEquiv.apply_symm_apply _ _)
  have hv : L (targetMapLinear (CommGroupScheme.groupHom e.hom) K (Additive.ofMul v)) =
      adjoint G K g (kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning v)) := by
    refine (congrArg (kernelBaseChangeLinearEquiv F K G K)
      (he.targetMapLinear_eq (Additive.ofMul v))).trans ?_
    rw [kernelBaseChangeLinearEquiv_adjoint, GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver]
    rfl
  constructor
  · intro h
    have h' := hv.symm.trans ((congrArg L (congrArg Additive.ofMul h)).trans hx')
    rw [← h', adjoint_inv_apply]
  · intro h
    apply Additive.ofMul.injective
    apply hL
    refine hv.trans (Eq.trans ?_ hx'.symm)
    rw [← h, ← adjoint_mul_apply, mul_inv_cancel, map_one]
    rfl

namespace OrdinaryContext

section Transport

omit [IsAlgClosed K]

variable {T U T' U' : CommGroupScheme (Spec (CommRingCat.of K))}

/-- Transport a torus isomorphism across changes of coordinates at its two ends. -/
def throughCharts (f : T ≅ T') (a : T ≅ U) (e : U ≅ U') : T' ≅ U' :=
  f.symm ≪≫ a ≪≫ e

theorem throughCharts_comp (f : T ≅ T') (a : T ≅ U) (e : U ≅ U') :
    f.hom ≫ (throughCharts f a e).hom = a.hom ≫ e.hom := by
  simp [throughCharts]

theorem throughCharts_pullback (f : T ≅ T') (a : T ≅ U) (e : U ≅ U')
    (χ : characterLattice U) :
    (throughCharts f a e).hom ≫ e.inv ≫ χ = f.inv ≫ a.hom ≫ χ := by
  simp [throughCharts]

end Transport

variable {S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space S}

/-- For a row, a direct image lies in the ambient stable toral class. -/
theorem ImageAt.mem_toralTargets (d : C.ImageAt y x) (hr : C.CarriesRoots) (hy : y ∈ C.Rows) :
    x ∈ C.toralTargets y := by
  obtain ⟨g, e, h, f, he, hf, hℓ⟩ := d.admissible
  let v := targetMap (CommGroupScheme.groupHom f.inv) K (d.Y.geometricPoint K)
  let a := throughCharts f.symm ((CBC).mapIso d.a) e.symm
  let w := targetMap (CommGroupScheme.groupHom a.hom) K v
  have hv : targetMap (CommGroupScheme.groupHom f.hom) K v = d.Y.geometricPoint K := by
    dsimp only [v]
    rw [← targetMap_comp_apply]
    change targetMap (CommGroupScheme.groupHom (f.inv ≫ f.hom)) K _ = _
    rw [Iso.inv_hom_id]
    exact Subtype.ext (Category.comp_id _)
  have hw : targetMap (CommGroupScheme.groupHom e.hom) K w = d.Z.geometricPoint K := by
    dsimp only [w]
    rw [← targetMap_comp_apply]
    change targetMap (CommGroupScheme.groupHom (a.hom ≫ e.hom)) K _ = _
    have ha : a.hom ≫ e.hom = f.hom ≫ (CBC).map d.a.hom := by simp [a, throughCharts]
    rw [ha]
    change targetMap (CommGroupScheme.groupHom f.hom ≫
      CommGroupScheme.groupHom ((CBC).map d.a.hom)) K _ = _
    rw [targetMap_comp_apply, hv, d.Y.geometricPoint_map d.Z d.a.hom d.point]
  have ha : ∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ a.hom = C.ell t := by
    intro t
    apply (cancel_mono e.hom).mp
    simpa [a, throughCharts] using hℓ t
  let Y : ToralPoint (pinningDatum C.pinH) K := (ToralCoordinates.coord v).toIntLinearMap
  have hY : y ∈ stableToralClass C.pinH Y :=
    ⟨v, fun _ => rfl, h⁻¹, (d.Y.geometricPoint_iff hf v).mp hv⟩
  have hX : x ∈ stableToralClass C.pinS (C.ambientCoordinates Y) :=
    ⟨w, fun χ => (C.ambientCoordinates_apply Y v (fun _ => rfl) a ha χ).symm, g⁻¹,
      (d.Z.geometricPoint_iff he w).mp hw⟩
  obtain ⟨Y', hY', hr'⟩ := (C.mem_rows_iff y).mp hy
  exact ⟨Y', hY', hr', mem_of_orbit_eq C.pinS hX
    (ambientCoordinates_orbit hr (orbit_eq_of_mem C.pinH hY hY'))⟩

end OrdinaryContext
end Langlands.Endoscopy.LieTrace
