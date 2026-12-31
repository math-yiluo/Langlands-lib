import Langlands.Stabilization.Local.WeightedPadic.TwistedRegularConull
import Langlands.Stabilization.TwistedElliptic.PinnedTwist
import Langlands.Endoscopy.MW.LatticeNorm
import Langlands.Endoscopy.SimultaneousTransfer.InversionNorm
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof
import Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.GroupScheme.Torus.MultiplicativeTypeSplitCategory
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.Representation.Plancherel.RationalOpenCellConullProof

/-! # A conull set of strongly regular twisted points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Opposite TopologicalSpace
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.TangentSmoothness Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace RegularConull

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K : Type} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {α : G ≅ G}

private theorem split_of_submodule {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (L : Submodule ℤ X) :
    IsSplitTorus (Diagonalizable.groupScheme (CommRingCat.of K) L).toGrp := by
  classical
  have : Module.Finite ℤ L := inferInstance
  have : Module.IsTorsionFree ℤ X := inferInstance
  have : Module.IsTorsionFree ℤ L := inferInstance
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  exact Diagonalizable.isSplitTorus _ (Module.Free.chooseBasis ℤ L).equivFun.toAddEquiv

/-- The diagonalizable group with the invariant character lattice supplies
an auxiliary target for the geometric norm chart. -/
private theorem quotient_torus (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (hT : IsSplitTorus T.toGrp) (a : T ≅ T) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of K))), IsSplitTorus U.toGrp ∧
      ∃ f : characterLattice U →+ characterLattice T,
        Endoscopy.TwistedTransferFactor.InvariantLatticeMap a f := by
  classical
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hT
  let A := (characterLattice.comapHom (CommGroupScheme.groupHom a.hom)).toIntLinearMap
  let L := LinearMap.ker (A - LinearMap.id)
  let U := Diagonalizable.groupScheme (CommRingCat.of K) L
  have hU : IsSplitTorus U.toGrp := split_of_submodule L
  let e := DiagonalizableCharacter.evalCharacterEquiv K L
  refine ⟨U, hU, L.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom,
    Subtype.val_injective.comp e.symm.injective, fun χ => ?_⟩
  have hc : χ ∈ L ↔ a.hom ≫ χ = χ := by
    unfold L
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  rw [← hc]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact (e.symm ψ).property
  · intro h
    exact ⟨e ⟨χ, h⟩, congrArg Subtype.val (e.symm_apply_apply ⟨χ, h⟩)⟩

private theorem exists_chart [IsAlgClosed K] (hG : IsConnectedReductive G) (α : G ≅ G) :
    ∃ (U : CommGroupScheme (Spec (CommRingCat.of K))) (_ : IsAffineHom U.toGrp.X.hom),
      Nonempty (NormChart α (Iso.refl U.toGrp)) := by
  have := hG.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  obtain ⟨P⟩ := splitPinningExistence K G hG T hT i hi
  obtain ⟨a, r, hr⟩ := TwistedElliptic.PinnedTwist.exists_pinned P α
  have hp : a.groupIso = adjointAt α r⁻¹ := by
    apply Iso.ext
    rw [adjointAt, hr, Iso.trans_hom, Iso.trans_hom, Category.assoc, ← innerIso_mul_hom,
      inv_mul_cancel, innerIso_one_hom, Category.comp_id]
  obtain ⟨U, hu, f, hf⟩ := quotient_torus P.torus P.isSplitTorus a.torusIso
  have : IsAffineHom U.toGrp.X.hom := hu.isAffineHom
  have : Smooth U.toGrp.X.hom := hu.smooth
  let Q := Inversion.torusPinning U hu (Iso.refl U.toGrp)
  let L : Endoscopy.MW.LatticeNorm P Q α := ⟨r⁻¹, a, hp, f, hf⟩
  exact ⟨U, inferInstance, ⟨L.chart⟩⟩

open Langlands.AlgebraicGeometry.Picard
open private RegularSlice.chart RegularSlice.origin RegularSlice.eval RegularSlice.split
  from Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
open private NormChart.lift_point from Langlands.Endoscopy.SimultaneousTransfer.NormFixed

/-- The torus directions cover the fixed tangent space. Together with the
orbit directions they span the tangent space of the entire twisted chart. -/
private theorem tangent [CharZero K] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α)
    {p : rationalPoints G} (hp : TwistedSemisimple α p)
    {T : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom T.X.hom]
    (i : T ⟶ G) (hi : IsClosedSubgroup i)
    (hle : endomorphismFixedSubgroup (adjointAt α p).hom ≤ SubgroupFunctor.range i) :
    IsTangentSurjectiveAt (G.X ⊗ T.X).hom G.X.hom (RegularSlice.chart (adjointAt α p).hom i).left
      (lift (1 : rationalPoints G) (1 : rationalPoints T)).left := by
  intro t ht
  rw [show _ ≫ (RegularSlice.chart (adjointAt α p).hom i).left = _ from
    congrArg CommaMorphism.left (RegularSlice.origin (adjointAt α p).hom i)] at ht
  let v := (Lie.kernelTangentEquiv G).symm ⟨t, ht⟩
  obtain ⟨x, y, hy, hxy⟩ := RegularSlice.split (adjointDifferential α p)
    (hp.ker_displacement hG ha) (Additive.ofMul v)
  have hym : y ∈ LinearMap.range (Lie.targetMapLinear i K) := by
    have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
    rw [← SubgroupFunctor.lie_eq_range _ _ _ hr]
    apply SubgroupFunctor.lie_mono K hle
    rw [SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
    exact congrArg (fun z => z.toMul.val) (sub_eq_zero.mp (LinearMap.mem_ker.mp hy)).symm
  obtain ⟨w, rfl⟩ := hym
  let a : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of (CommRingCat.of K) (DualNumber K))) :=
    Over.homMk (dualNumberAugmentation K) dualNumberAugmentation_comp_dualNumberProjection
  let z := lift x.toMul.val w.toMul.val
  have hz : a ≫ z = lift (1 : rationalPoints G) (1 : rationalPoints T) := by
    rw [comp_lift]
    congr 1
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv G x.toMul).property.2
    · exact Over.OverMorphism.ext (Lie.kernelTangentEquiv T w.toMul).property.2
  have he : z ≫ RegularSlice.chart (adjointAt α p).hom i = v.val := by
    rw [RegularSlice.eval, lift_fst, lift_snd_assoc, lift_fst_assoc]
    exact congrArg (fun z => z.toMul.val) hxy
  exact ⟨z.left, ⟨Over.w z, congrArg CommaMorphism.left hz⟩, congrArg CommaMorphism.left he⟩

/-- Restrict to a prescribed open neighborhood of a point of tangent surjectivity.
The image contains a nonempty open with lifts over the algebraically closed field. -/
private theorem open_image [IsAlgClosed K] {X Y : Over (Spec (CommRingCat.of K))}
    [Smooth X.hom] [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) (x : RationalPoint K X)
    (ht : IsTangentSurjectiveAt X.hom Y.hom f.left x.left)
    {U : Set X.left} (ho : IsOpen U) (hx : x.left (IsLocalRing.closedPoint K) ∈ U) :
    ∃ V : Set Y.left, IsOpen V ∧ V.Nonempty ∧
      ∀ y : RationalPoint K Y, y.left (IsLocalRing.closedPoint K) ∈ V →
        ∃ z : RationalPoint K X, z ≫ f = y ∧ z.left (IsLocalRing.closedPoint K) ∈ U := by
  have := locallyOfFinitePresentation_of_comp_eq f.left (Over.w f)
  let D := f.left.smoothLocus
  have hxD : x.left (IsLocalRing.closedPoint K) ∈ D :=
    mem_smoothLocus_of_isTangentSurjectiveAt f.left (Over.w f) (Over.w x) ht
  have : Smooth (D.ι ≫ f.left) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  have hn : (D.ι ⁻¹' U).Nonempty := ⟨⟨_, hxD⟩, hx⟩
  refine ⟨_, (D.ι ≫ f.left).isOpenMap _ (ho.preimage D.ι.continuous), hn.image _, ?_⟩
  rintro y ⟨z, hz, he⟩
  exact NormChart.lift_point f ho y ⟨D.ι z, hz, he⟩

open private NormChart.regular_torus NormChart.geometric_order
  from Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass

omit [IsAffineHom G.X.hom] in
private theorem mul_right (a b : rationalPoints G) :
    a ≫ (GrpObj.mulRight (A := G.X) b).hom = a * b := by
  simp only [GrpObj.mulRight, Hom.mul_def, comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]
  rfl

/-- Vary the pinned torus parameter within its regular open and conjugate.
The slice at one regular parameter has open image locally. -/
private theorem geometric_open [IsAlgClosed K] [CharZero K]
    (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α) :
    ∃ V : Set G.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ y : rationalPoints G, y.left (IsLocalRing.closedPoint K) ∈ V →
        ∃ q : rationalPoints G, Nonempty (RegularModel α q) ∧
          ∃ g, (rationalTwist α).conj g q = y := by
  obtain ⟨U, hU, ⟨N⟩⟩ := exists_chart hG α
  let T := N.P.torus
  have : Smooth G.X.hom := hG.smooth
  have hT : Smooth T.X.hom := N.P.isSplitTorus.smooth
  have : Smooth (G.X ⊗ T.X).hom := smooth_tensor _ _ hG.smooth hT
  obtain ⟨W, ho, hn, hw⟩ := NormChart.regular_torus N ha
  have hr (t : rationalPoints T.toGrp) (ht : t.left (IsLocalRing.closedPoint K) ∈ W) :
      Nonempty (RegularModel α (N.sourceT t * N.e)) := by
    apply hw t
    rintro _ ⟨a, rfl⟩
    rw [@Subsingleton.elim (PrimeSpectrum K) inferInstance a (IsLocalRing.closedPoint K)]
    exact ht
  obtain ⟨t, ht⟩ := Langlands.AlgebraicGeometry.ClosedRationalPoints.exists_rationalPoint_mem
    (X := T.X) ⟨W, ho⟩ hn
  obtain ⟨m⟩ := hr t ht
  let p := N.sourceT t * N.e
  let f := RegularSlice.chart (adjointAt α p).hom N.P.inclusion
  let x := lift (1 : rationalPoints G) (1 : rationalPoints T.toGrp)
  let a := GrpObj.mulRight (A := T.X) t
  let s := snd G.X T.X ≫ a.hom
  have hx : x ≫ s = t := by
    rw [show x ≫ s = (1 : rationalPoints T.toGrp) ≫ a.hom from lift_snd_assoc _ _ _,
      mul_right, one_mul]
  have htan := tangent hG ha m.semisimple N.P.inclusion N.P.isMaximalTorus.2.1
    (N.fixed_le_sourceT t m)
  obtain ⟨D, hd, hne, hlift⟩ := open_image f x htan (ho.preimage s.left.continuous) (by
    change (x ≫ s).left (IsLocalRing.closedPoint K) ∈ W
    rwa [hx])
  let r := GrpObj.mulRight (A := G.X) p
  have hn' : (r.inv.left ⁻¹' D).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    refine ⟨r.hom.left v, ?_⟩
    change r.inv.left (r.hom.left v) ∈ D
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, r.hom_inv_id, Over.id_left]
    exact hv
  refine ⟨_, hd.preimage r.inv.left.continuous, hn', fun y hy => ?_⟩
  obtain ⟨w, he, hw⟩ := hlift (y ≫ r.inv) hy
  let g : rationalPoints G := w ≫ fst G.X T.X
  let z : rationalPoints T.toGrp := w ≫ snd G.X T.X
  have hz : (z * t).left (IsLocalRing.closedPoint K) ∈ W := by
    rw [← mul_right, show z ≫ a.hom = w ≫ s from Category.assoc _ _ _]
    exact hw
  refine ⟨_, hr (z * t) hz, g, ?_⟩
  have hf : w ≫ f = g⁻¹ * N.sourceT z * rationalPoints.map (adjointAt α p).hom g := by
    simp only [f, RegularSlice.eval, g, z, T, NormChart.sourceT, rationalPoints.map_apply,
      Category.assoc]
  rw [map_mul, mul_assoc, conj_at_origin α p, ← hf, he, ← mul_right,
    Category.assoc, r.inv_hom_id, Category.comp_id]

open private LeviDescent.regularOfConj
  from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

/-- The field extension projection is open. Above a rational point its fibre
is a singleton, so the geometric conjugacy description gives regularity there. -/
private theorem rational_open [CharZero K] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder α) :
    ∃ V : Set G.X.left, IsOpen V ∧ V.Nonempty ∧
      ∀ p : rationalPoints G, p.left (IsLocalRing.closedPoint K) ∈ V →
        Nonempty (RegularModel α p) := by
  let L := AlgebraicClosure K
  let π := pullback.fst G.X.hom (toAlgebraicClosure K)
  have hB := hG.baseChange_toAlgebraicClosure
  have := hB.isAffineHom
  obtain ⟨n, hn, t, ht⟩ := ha
  have hb : FiniteGeometricOuterOrder (geometricTwist α) := NormChart.geometric_order n hn t ht
  obtain ⟨U, ho, hn, hu⟩ := geometric_open hB hb
  refine ⟨π '' U, π.isOpenMap _ ho, hn.image π, fun p hp => ?_⟩
  obtain ⟨y, hy, hpy⟩ := hp
  let p' : rationalPoints (geometricGroup G) := geometricRationalPoint (K := L) G.X p
  have hyr : y ∈ Set.range p'.left := by
    change y ∈ Set.range (geometricRationalPoint (K := L) G.X p).left
    rw [range_geometricRationalPoint]
    exact ⟨_, hpy.symm⟩
  obtain ⟨z, hz⟩ := hyr
  have hp' : baseChangeBasePoint (toAlgebraicClosure K) G p = p' :=
    geometricRationalPointHom_apply (K := L) G p
  obtain ⟨q, ⟨m⟩, x, hx⟩ := hu p' (by
    rw [@Subsingleton.elim (PrimeSpectrum L) inferInstance (IsLocalRing.closedPoint L) z, hz]
    exact hy)
  exact LeviDescent.regularOfConj m (hx.trans hp'.symm)

end RegularConull

open Plancherel.RationalCellConull

/-- The exceptional points lie over a proper Zariski closed set, whose
rational preimage has Haar measure zero. -/
theorem regularConull : RegularConull := by
  intro F _ _ _ _ _ M
  let := M.D.reductive.smooth
  let := M.D.reductive.connectedSpace
  obtain ⟨hnoeth, hint⟩ := noetherian_and_integral F M.G
  let := hnoeth
  let := hint
  let : M.D.dg.InnerRegular := ((rationalPointHaarRegularity F M.G).2 M.D.dg M.D.haar).2
  obtain ⟨V, ho, ⟨v, hv⟩, hr⟩ := RegularConull.rational_open M.D.reductive M.D.finiteOrder
  let Z : Closeds M.G.X.left := ⟨Vᶜ, ho.isClosed_compl⟩
  have hz : Z ≠ ⊤ := by
    intro h
    have hv' : v ∈ Z := by rw [h]; exact Set.mem_univ _
    exact hv' hv
  have hnull := Langlands.MeasureTheory.noetherianClosedNull
    (rationalPoints M.G) M.G.X.left M.D.dg
    (fun p : rationalPoints M.G => p.left (IsLocalRing.closedPoint F))
    (rationalLocalDensity F M.G.X).1
    (leftTranslationHomeomorph F M.G) (evaluation_mul F M.G)
    (interior_evaluation_preimage_eq_empty F M.G.X) Z hz
  rw [ae_iff]
  exact measure_mono_null (fun p hp hpV => hp (hr p hpV)) hnull

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
