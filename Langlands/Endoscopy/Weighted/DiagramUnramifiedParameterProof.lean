import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameter
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.Endoscopy.Weighted.DiagramLieParameterProof
import Langlands.Endoscopy.Weighted.DiagramAmbientRegularProof
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.Geometry.Building.TameDescent.FiniteFixedSmooth
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof
import Langlands.Endoscopy.Weighted.DiagramShiftStabilityProof

/-! # The shifted stable Lie parameter in an unramified diagram

The module proves `DiagramUnramifiedParameterStatement`, first as
`diagramUnramifiedParameter_of` from the statements on the geometric torus
representatives (`DiagramUnramifiedSplittingStatement`) and on the geometric orbit of a
central shift (`DiagramShiftStabilityStatement`), and then unconditionally as
`diagramUnramifiedParameter` from their proofs.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped GeometricLie

universe u v

namespace DiagramUnramifiedParameterProof

/-- A torus transport into `M` composes with a homomorphism `j : M ⟶ M'`:
the conjugating points and the subgroup are pushed forward along `j`. -/
theorem isDiagramTorusTransport_comp {F K : Type} [Field F] [Field K] [Algebra F K]
    {M M' : GroupScheme (Spec (CommRingCat.of F))} {g n : DiagramPinned F K}
    {i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M} {f : n.group ⟶ M}
    {e : g.datum.Y ≃ₗ[ℤ] n.datum.Y} {N : Subgroup (M.affinePoints (CommAlgCat.of F K))}
    {y : M.affinePoints (CommAlgCat.of F K)} (j : M ⟶ M')
    (h : IsDiagramTorusTransport g n i f e N y) :
    IsDiagramTorusTransport g n (i ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map j)
      (f ≫ j) e (N.map (M.affinePointsTarget j (CommAlgCat.of F K)))
      (M.affinePointsTarget j (CommAlgCat.of F K) y) := by
  obtain ⟨d, hd, a, haN, ha⟩ := h
  refine ⟨d, hd, M.affinePointsTarget j _ a, ⟨a, haN, rfl⟩, ?_⟩
  have hp : (baseChangeCoeffEquiv F K M).symm (y * a) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map j).hom.hom =
        (baseChangeCoeffEquiv F K M').symm
          (M.affinePointsTarget j _ y * M.affinePointsTarget j _ a) := by
    apply (baseChangeCoeffEquiv F K M').injective
    have := baseChangeCoeffEquiv_map F K j ((baseChangeCoeffEquiv F K M).symm (y * a))
    simp only [rationalPoints.map_apply, MulEquiv.apply_symm_apply] at this ⊢
    exact this.trans (map_mul _ _ _)
  rw [Functor.map_comp]
  simp only [← Category.assoc] at ha ⊢
  rw [ha, Category.assoc, Category.assoc, Langlands.GroupScheme.innerIso_hom_comp, hp]

section Represents

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M E : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom E.X.hom]

/-- The differential of an isomorphism of group schemes is injective. -/
theorem targetMapLinear_injective (φ : M ≅ E) :
    Function.Injective (Lie.targetMapLinear φ.hom K) := by
  intro x y hxy
  have h := congrArg (Lie.targetMapLinear φ.inv K) hxy
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, ← DiagramLeviCoverProof.targetMapLinear_comp,
    Iso.hom_inv_id] at h
  have hid : ∀ v : Additive (lieKernel M K), Lie.targetMapLinear (𝟙 M) K v = v := by
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    change v.toMul.val ≫ (𝟙 M : M ⟶ M).hom.hom = v.toMul.val
    rw [Grp.id_hom_hom, Category.comp_id]
  rwa [hid, hid] at h

/-- Transport of a toral conjugacy criterion along an isomorphism `φ : M ≅ E`.  If every
vector of a nonempty set `W` of geometric vectors of `M` is carried by `φ` into the
geometric orbit of `Z₀`, then a rational vector `Y` of `M` has its image conjugate to `Z₀`
in `E` exactly when its extension is conjugate in `M` to a vector of `W`. -/
theorem exists_smul_iff (φ : M ≅ E) (Z₀ : Additive (lieKernel E K))
    (W : Set (Additive (lieKernel M K))) (hW : W.Nonempty)
    (htr : ∀ w ∈ W, ∃ a : Lie.AffinePoints E K,
      adjoint E K a Z₀ = Lie.targetMapLinear φ.hom K w)
    (Y : Additive (lieKernel M F)) :
    (∃ r : GeometricLie.Points K E,
      r • lieKernelMapLinear E (Algebra.ofId F K) (Lie.targetMapLinear φ.hom F Y) = Z₀) ↔
      ∃ w ∈ W, ∃ r : Lie.AffinePoints M K,
        adjoint M K r (lieKernelMapLinear M (Algebra.ofId F K) Y) = w := by
  rw [lieKernelMapLinear_targetMapLinear φ.hom (Algebra.ofId F K) Y]
  have hinj := targetMapLinear_injective (K := K) φ
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨w, hw⟩ := hW
    obtain ⟨a, ha⟩ := htr w hw
    refine ⟨w, hw, (a * r) ≫ φ.inv.hom.hom, hinj ?_⟩
    rw [lieKernelHomLinear_adjoint, ← ha, ← hr]
    have hc : ((a * r) ≫ φ.inv.hom.hom) ≫ φ.hom.hom.hom = a * r := by
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    rw [hc, map_mul, Module.End.mul_apply]
    rfl
  · rintro ⟨w, hw, r, hr⟩
    obtain ⟨a, ha⟩ := htr w hw
    refine ⟨a⁻¹ * (r ≫ φ.hom.hom.hom), ?_⟩
    change adjoint E K (a⁻¹ * (r ≫ φ.hom.hom.hom)) _ = Z₀
    rw [map_mul, Module.End.mul_apply, ← lieKernelHomLinear_adjoint, hr, ← ha,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Represents

/-- The neutral fixed group of an automorphism of finite order of an affine group scheme
locally of finite type over a field is a closed subgroup.  The fixed subgroup of `α` is the
fixed-point subgroup of the cyclic group of order `m` acting through `α`, hence closed, and
the open immersion of the neutral component into it is closed as well. -/
theorem isClosedSubgroup_of_isConnectedFixed {K : Type u} [Field K]
    {G D : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1)
    {i : D ⟶ G} (hi : IsConnectedFixed α i) : IsClosedSubgroup i := by
  obtain ⟨-, C, f, j, hrep, hj, rfl⟩ := hi
  have : IsOpenImmersion j.hom.hom.left := hj
  have : NeZero m := ⟨hm.ne'⟩
  -- The cyclic group of order `m` acting through `α`.
  let Θ : Type u := ULift.{u} (Multiplicative (ZMod m))
  let fZ : ℤ →+ Additive (Aut G) := zmultiplesHom _ (Additive.ofMul α)
  have hfZ : fZ m = 0 := by
    change ((m : ℕ) : ℤ) • Additive.ofMul α = 0
    rw [← ofMul_zpow, zpow_natCast, hαm, ofMul_one]
  let θ₀ : Multiplicative (ZMod m) →* Aut G :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift m ⟨fZ, hfZ⟩)
  let θ : Θ →* Aut G := θ₀.comp MulEquiv.ulift.toMonoidHom
  let s : Θ := ULift.up (Multiplicative.ofAdd 1)
  have hθs : θ s = α := by
    change Additive.toMul ((ZMod.lift m ⟨fZ, hfZ⟩) 1) = α
    rw [← Int.cast_one, ZMod.lift_coe]
    change Additive.toMul ((1 : ℤ) • Additive.ofMul α) = α
    rw [one_zsmul, toMul_ofMul]
  have hs : ∀ t : Θ, t ∈ Subgroup.zpowers s := by
    intro t
    refine ⟨((Multiplicative.toAdd t.down).val : ℤ), ?_⟩
    apply MulEquiv.ulift.injective
    change (Multiplicative.ofAdd (1 : ZMod m)) ^ (((Multiplicative.toAdd t.down).val : ℤ)) =
      t.down
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hrepθ : Geometry.Building.IsFixedPointRepresentation θ f :=
    (Geometry.Building.isFixedPointRepresentation_iff_endomorphismFixed θ f hs).mpr
      (by rw [hθs]; exact hrep)
  have : IsClosedImmersion f.hom.hom.left := hrepθ.isClosedSubgroup
  have : LocallyOfFiniteType C.X.hom := by
    have h : LocallyOfFiniteType (f.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  have : IsClosedImmersion j.hom.hom.left := isClosedImmersion_of_isOpenImmersion_of_field j
  change IsClosedImmersion (j ≫ f).hom.hom.left
  rw [Grp.comp_hom_hom, Over.comp_left]
  infer_instance

end DiagramUnramifiedParameterProof

open DiagramUnramifiedParameterProof

attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

set_option maxHeartbeats 1600000 in
/-- The shifted stable Lie parameter, assuming the geometric torus representatives of the
three summands of the inverse and the Galois stability of the geometric orbit of a central
shift. -/
theorem diagramUnramifiedParameter_of (hS : DiagramUnramifiedSplittingStatement.{v})
    (hT : DiagramShiftStabilityStatement) : DiagramUnramifiedParameterStatement.{v} := by
  intro F _ _ _ _ _ D Z X B O ε Q m a h b g p n L C P U I S A R
  dsimp only
  intro hb
  have hLP := diagramLieParameter L hb
  have hReal : U.Realizes R := (hS R A.twist A.projection).2 U
  have hrange : (n.group.affinePointsTarget A.inclusion
      (CommAlgCat.of F (SeparableClosure F))).range = Q.point.twist.N := by
    ext z
    simp only [MonoidHom.mem_range, HyperspecialTwistData.N, affinePointsTarget_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨n.group.affinePointsTarget A.right.hom _ x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨Q.point.twist.D.affinePointsTarget A.right.inv _ x, ?_⟩
      simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom]
      rw [show A.right.inv ≫ A.inclusion = Q.point.twist.i from Iso.inv_hom_id_assoc _ _]
  have htransport : IsDiagramTorusTransport g n
      (U.target ≫ (GroupScheme.baseChange
        (algebraBaseMap F (SeparableClosure F))).map Q.point.twist.i)
      A.inclusion S.inner
      (n.group.affinePointsTarget A.inclusion (CommAlgCat.of F (SeparableClosure F))).range 1 := by
    rw [hrange]
    have hc := isDiagramTorusTransport_comp Q.point.twist.i A.second
    rwa [← MonoidHom.range_eq_map, map_one] at hc
  refine ⟨?closed, hrange, hReal.2.1, hrange ▸ htransport, hLP.1, hLP.2.1, ?main⟩
  case closed =>
    have : Smooth D.G.X.hom := D.redG.smooth
    exact IsClosedSubgroup.iso_comp A.right
      (isClosedSubgroup_of_isConnectedFixed Q.point.twist.α Q.point.twist.pos
        Q.point.twist.power Q.point.twist.neutral)
  case main =>
    intro Y x y
    obtain ⟨s₀, z₀, hs₀⟩ := hLP.2.1
    obtain ⟨Z₀, hZ₀, htr⟩ := diagramToralTransport m U.source
      (diagramFirstCoordinates (SeparableClosure F) L.T (x, y))
    have hZ : Z₀ = sourceVector (L := L) R x y := by
      have h1 : diagramTorusImages m U.source (L.sourcePoint x y) = {Z₀} := hZ₀
      rw [(hReal.2.2 s₀ z₀ hs₀ x y).1] at h1
      exact (Set.singleton_eq_singleton_iff.mp h1).symm
    obtain ⟨hWne, hcls, htrW⟩ := htr _ _ _ _ _ A.first
    simp only [LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, LinearMap.id_apply]
      at hWne hcls htrW
    have hrep : A.Represents R Y x y ↔ Y ∈ stableToralClass m.pin (L.sourcePoint x y) := by
      refine Iff.trans ?_ (hcls Y).symm
      rw [DiagramUnramifiedAlignment.Represents, ← hZ]
      refine exists_smul_iff A.left Z₀ _ hWne (fun w hw => ?_) Y
      obtain ⟨a, -, ha⟩ := htrW w hw
      exact ⟨a, by rw [ha, inv_one, map_one, Module.End.one_apply]⟩
    refine ⟨hrep, fun hY γB hreg => ?_⟩
    have : CharZero (SeparableClosure F) :=
      charZero_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective
    obtain ⟨hroots, hgreg, exp, hexp0, hexp⟩ := hreg
    have hamb := fun s z (hs : IsDiagramSplitting (SeparableClosure F) L.C s z) =>
      (diagramAmbientRegular L.T L.P L.C).2 _ _ hroots hgreg exp hexp0 s z hs x y hexp
    have hXreg : ToralRegular (L.sourcePoint x y) := (hamb s₀ z₀ hs₀).1
    have hpar := hLP.2.2 _ hXreg Y (hrep.mp hY)
    refine ⟨hXreg, hpar.1, fun q hq => ?_⟩
    obtain ⟨hq1ne, -, -, hqreal⟩ := hpar.2 q hq
    obtain ⟨ψ, hψ⟩ := hLP.1
    obtain ⟨-, hq1₀, hcent₀, -⟩ := hqreal ψ hψ s₀ z₀ hs₀ x y rfl
    have hshift₀ := diagramLeviShift S (s₀ x) (z₀ y).1 (z₀ y).2 ((hamb s₀ z₀ hs₀).2.2 _) q.2
      hcent₀ (hq1₀ ▸ hq1ne)
    have hmem : ∀ s z, IsDiagramSplitting (SeparableClosure F) L.C s z →
        targetVector (L := L) R x y ∈ diagramTorusImages g
          (U.target ≫ (GroupScheme.baseChange
            (algebraBaseMap F (SeparableClosure F))).map Q.point.twist.i)
          (diagramToralPoint g.datum (SeparableClosure F)
            (diagramSecondCoordinates (SeparableClosure F) L.C (s x, z y))) := by
      intro s z hs
      rw [(hReal.2.2 s z hs x y).2]
      exact Set.mem_singleton _
    obtain ⟨Z₁, hZ₁⟩ := hshift₀.2.1.exists
    have hstab := fun Z' (hZ' : S.Transports q.2 Z') =>
      hT S _ A.inclusion htransport (s₀ x) (z₀ y).1 (z₀ y).2 ((hamb s₀ z₀ hs₀).2.2 _)
        (hq1₀ ▸ hq1ne) q.2 hcent₀ Z' hZ' _ (hmem s₀ z₀ hs₀)
    dsimp only [DiagramUnramifiedAlignment.Descent]
    refine ⟨hq1ne, ?_, hshift₀.2.1, fun Z' hZ' => ⟨?_, fun s z hs => ?_⟩⟩
    · have hG := (hstab Z₁ hZ₁).2
      rwa [hrange] at hG
    · have hO := (hstab Z' hZ').1
      rwa [hrange, ← hq1₀] at hO
    · obtain ⟨-, hq1, hcent, -⟩ := hqreal ψ hψ s z hs x y rfl
      have hshift := diagramLeviShift S (s x) (z y).1 (z y).2 ((hamb s z hs).2.2 _) q.2
        hcent (hq1 ▸ hq1ne)
      refine ⟨(hamb s z hs).2.2 _, hmem s z hs, ?_, fun ψ' hψ' => hqreal ψ' hψ' s z hs x y rfl⟩
      rw [hq1]
      exact ((hshift.2.2 Z' hZ').2.1)

/-- **The shifted stable Lie parameter in an unramified diagram.** -/
theorem diagramUnramifiedParameter : DiagramUnramifiedParameterStatement.{v} :=
  diagramUnramifiedParameter_of diagramUnramifiedSplitting diagramShiftStability

end Langlands.Endoscopy.Weighted
