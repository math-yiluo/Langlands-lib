import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Endoscopy.LieTrace.CartanChart
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof

/-! # Transport of centralizer measures along ordinary Lie diagrams -/

noncomputable section
universe u

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel HarmonicAnalysis MeasureTheory Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel NNReal ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {x : Space G} {y : Space H}

namespace RegularChart

/-- Rational points of the chart torus identify with the actual stabilizer. -/
def points (X : RegularChart x) [IsAffineHom X.T.toGrp.X.hom] :
    rationalPoints X.T.toGrp ≃ₜ* torus G x :=
  ((stabilizerStatement G x).2 X.i X.maximal.2.1 X.represents).choose

theorem points_apply (X : RegularChart x) [IsAffineHom X.T.toGrp.X.hom]
    (s : rationalPoints X.T.toGrp) : (X.points s).val = rationalPoints.map X.i s :=
  ((stabilizerStatement G x).2 X.i X.maximal.2.1 X.represents).choose_spec s

/-- Transport on stabilizers induced by a specified isomorphism of the tori. -/
def torusMap (X : RegularChart x) (Y : RegularChart y) (a : X.T ≅ Y.T) :
    torus G x ≃ₜ* torus H y := by
  have := X.isAffineHom
  have := Y.isAffineHom
  let b : rationalPoints X.T.toGrp ≃ₜ* rationalPoints Y.T.toGrp :=
    { rationalPoints.mapEquiv (torusGroupIso a) with
      continuous_toFun := continuous_rationalPointMap F (torusGroupIso a).hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F (torusGroupIso a).inv.hom.hom }
  exact X.points.symm.trans (b.trans Y.points)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem continuous_cartan_linear {V : Type u} [AddCommGroup V] [Module F V]
    [TopologicalSpace V] [IsModuleTopology F V] [ContinuousAdd V]
    (f : Cartan G x →ₗ[F] V) : Continuous f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have he : ⇑f = g ∘ Subtype.val := funext fun v => (LinearMap.congr_fun hg v).symm
  rw [he]
  exact (IsModuleTopology.continuous_of_linearMap g).comp continuous_subtype_val

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType H.X.hom] in
theorem continuous_cartan (e : Cartan G x ≃ₗ[F] Cartan H y) : Continuous e := by
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have : ContinuousAdd (Space H) := IsModuleTopology.toContinuousAdd F _
  exact (continuous_cartan_linear ((Cartan H y).subtype ∘ₗ e.toLinearMap)).subtype_mk _

variable [CharZero F] {X : RegularChart x} {Y : RegularChart y} {a : X.T ≅ Y.T}
  {e : Cartan G x ≃ₗ[F] Cartan H y}

/-- On a neighborhood of zero the specified Cartan map and the rational
stabilizer map intertwine the two exponential graphs. -/
theorem Induces.exp (h : X.Induces Y a e) :
    ∃ U : Set (Cartan G x), IsOpen U ∧ 0 ∈ U ∧
      ∀ v ∈ U, ∀ t : torus G x, IsLieExponential G v.val t.val →
        IsLieExponential H (e v).val (X.torusMap Y a t).val := by
  have := X.isAffineHom
  have := Y.isAffineHom
  have := X.maximal.1.smooth
  have := Y.maximal.1.smooth
  have : Mono X.i.hom.hom := X.represents.1
  have : IsModuleTopology F (Space X.T.toGrp) := ⟨rfl⟩
  have : ContinuousAdd (Space X.T.toGrp) := IsModuleTopology.toContinuousAdd F _
  obtain ⟨d, hd⟩ := TorusChart.exists_chart X.maximal.1
  refine ⟨X.cartanEquiv.symm ⁻¹' (d.src : Set _),
    d.op.preimage (continuous_cartan_linear X.cartanEquiv.symm.toLinearMap),
    ?_, ?_⟩
  · change X.cartanEquiv.symm 0 ∈ d.src
    rw [X.cartanEquiv.symm.map_zero]
    exact d.src.zero_mem
  intro v hv t ht
  let w := X.cartanEquiv.symm v
  have hw : Lie.targetMapLinear X.i F w = v.val :=
    congrArg Subtype.val (X.cartanEquiv.apply_symm_apply v)
  have htw := (hd w hv).map X.i
  rw [hw] at htw
  have he : t = X.points (d.f w) := by
    apply Subtype.ext
    rw [X.points_apply]
    exact CartanExponentialProof.lieExponential_unique ht htw
  obtain ⟨s, hs, hse⟩ := h v
  have hs' : Additive.ofMul s = w := Lie.targetMapLinear_injective X.i F
    ((congrArg Additive.ofMul hs).trans hw.symm)
  have hw' : Lie.targetMapLinear Y.i F (Lie.targetMapLinear (torusGroupIso a).hom F w) =
      (e v).val := by
    rw [← hs']
    exact congrArg Additive.ofMul hse
  rw [he]
  have htm : X.torusMap Y a (X.points (d.f w)) =
      Y.points (rationalPoints.map (torusGroupIso a).hom (d.f w)) := by
    change Y.points (rationalPoints.map (torusGroupIso a).hom
      (X.points.symm (X.points (d.f w)))) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  rw [htm, Y.points_apply, ← hw']
  exact ((hd w hv).map (torusGroupIso a).hom).map Y.i

open OrbitMeasuresProof in
/-- A torus isomorphism transports the exponential comparison of measures
along its induced map on Cartans. -/
theorem Induces.cartanExponential_map (h : X.Induces Y a e)
    {dV : Measure (Cartan G x)} {dt : Measure (torus G x)} (hdt : CartanExponential G x dV dt) :
    CartanExponential H y (dV.map e) (dt.map (X.torusMap Y a)) := by
  let φ : Cartan G x ≃ₜ Cartan H y := ⟨e.toEquiv, continuous_cartan e, continuous_cartan e.symm⟩
  let κ := X.torusMap Y a
  have hφ0 : φ 0 = 0 := e.map_zero
  have hφs0 : φ.symm 0 = 0 := e.symm.map_zero
  obtain ⟨A, hA, h0A, hnat⟩ := h.exp
  obtain ⟨U, hU, h0U, hex, hm⟩ := hdt
  have hφexp : ∀ v ∈ U ∩ A, ∀ t : torus G x, IsLieExponential G v.val t.val ↔
      IsLieExponential H (φ v).val (κ t).val := by
    intro v hv t
    refine ⟨hnat v hv.2 t, fun ht => ?_⟩
    obtain ⟨s, hs, -⟩ := hex _ hv.1
    have hst : κ s = κ t :=
      Subtype.ext (CartanExponentialProof.lieExponential_unique (hnat v hv.2 s hs) ht)
    rwa [← κ.injective hst]
  change CartanExponential H y (dV.map φ) (dt.map κ)
  refine ⟨φ.symm ⁻¹' (U ∩ A), (hU.inter hA).preimage φ.symm.continuous,
    ?_, fun v hv => ?_, fun W hW hWo h0W => ?_⟩
  · change φ.symm 0 ∈ U ∩ A
    rw [hφs0]
    exact ⟨h0U, h0A⟩
  · obtain ⟨t, ht, -⟩ := hex _ hv.1
    have hexp := (hφexp _ hv t).mp ht
    rw [φ.apply_symm_apply] at hexp
    exact ⟨κ t, hexp, fun s hs =>
      Subtype.ext (CartanExponentialProof.lieExponential_unique hs hexp)⟩
  · have hWs : φ ⁻¹' W ⊆ U ∩ A := fun v hv => by simpa using hW hv
    have hWo' := hWo.preimage φ.continuous
    have h0' : (0 : Cartan G x) ∈ φ ⁻¹' W := by simpa [hφ0] using h0W
    rw [map_apply_homeo, map_apply_mulEquiv, hm _ (hWs.trans Set.inter_subset_left) hWo' h0']
    congr 1
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, ht⟩
      exact ⟨φ v, hv, (hφexp v (hWs hv) t).mp ht⟩
    · rintro ⟨v, hv, ht⟩
      refine ⟨φ.symm v, by simpa using hv, (hφexp _ (hW hv) t).mpr ?_⟩
      rwa [φ.apply_symm_apply]

/-- The exponential comparisons determine the two Haar measures up to
transport by the same torus isomorphism. -/
theorem Induces.map_haar (h : X.Induces Y a e)
    {dV : Measure (Cartan G x)} {dt : Measure (torus G x)} {ds : Measure (torus H y)}
    [dt.IsHaarMeasure] [ds.IsHaarMeasure] (hV : dV.IsAddHaarMeasure)
    (ht : CartanExponential G x dV dt) (hs : CartanExponential H y (dV.map e) ds) :
    dt.map (X.torusMap Y a) = ds := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsModuleTopology F (Space H) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := IsModuleTopology.isTopologicalAddGroup F (Space H)
  have hhaar : (dV.map e).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map dV e.toAddEquiv (continuous_cartan e) (continuous_cartan e.symm)
  exact ((cartanExponentialExists H y Y.regular).2.1 (dV.map e) hhaar).unique
    ⟨ContinuousMulEquiv.isHaarMeasure_map dt _, h.cartanExponential_map ht⟩ ⟨inferInstance, hs⟩

end RegularChart

section Compact

variable {S T : Type*} [Group S] [TopologicalSpace S] [MeasurableSpace S]
  [Group T] [TopologicalSpace T] [MeasurableSpace T]
  {mu ν : Measure S} {r s : ℝ≥0}

/-- The mass of the largest compact subgroup, in the convention of
`Weighted.LieSumData.Measures.Standard`. -/
def HasCompactMass (mu : Measure S) (r : ℝ≥0) : Prop :=
  ∃ J : Subgroup S, IsCompact (J : Set S) ∧
    (∀ L : Subgroup S, IsCompact (L : Set S) → L ≤ J) ∧ mu (J : Set S) = r

theorem HasCompactMass.unique (hr : HasCompactMass mu r) (hs : HasCompactMass mu s) :
    r = s := by
  obtain ⟨J, hc, hm, hJ⟩ := hr
  obtain ⟨L, hd, hn, hL⟩ := hs
  obtain rfl := le_antisymm (hm _ hd) (hn _ hc)
  exact ENNReal.coe_injective (hJ.symm.trans hL)

theorem HasCompactMass.map [BorelSpace S] [BorelSpace T] (hr : HasCompactMass mu r)
    (e : S ≃ₜ* T) : HasCompactMass (mu.map e) r := by
  obtain ⟨J, hc, hm, hJ⟩ := hr
  refine ⟨J.map e.toMulEquiv.toMonoidHom, hc.image e.continuous, ?_, ?_⟩
  · intro L hL y hy
    have hle := hm (L.map e.symm.toMulEquiv.toMonoidHom) (hL.image e.symm.continuous)
    exact ⟨e.symm y, hle ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · have hpre : e ⁻¹' (J.map e.toMulEquiv.toMonoidHom : Set T) = (J : Set S) := by
      change e ⁻¹' (e '' (J : Set S)) = _
      exact Set.preimage_image_eq _ e.injective
    rwa [OrbitMeasuresProof.map_apply_mulEquiv, hpre]

/-- A Haar measure is the compact mass times the one with compact mass one. -/
theorem HasCompactMass.eq_smul [BorelSpace S] [T2Space S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [mu.IsHaarMeasure] [ν.IsHaarMeasure]
    (hr : HasCompactMass mu r) (hν : HasCompactMass ν 1) : mu = r • ν := by
  have hm := Measure.isMulLeftInvariant_eq_smul mu ν
  obtain ⟨J, hc, hmax, hJ⟩ := hν
  have hs : HasCompactMass mu (Measure.haarScalarFactor mu ν) := by
    refine ⟨J, hc, hmax, ?_⟩
    refine (congrArg (fun m : Measure S => m (J : Set S)) hm).trans ?_
    rw [Measure.smul_apply, hJ, ENNReal.coe_one, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [hr.unique hs]
  exact hm

end Compact

open Plancherel in
/-- The common norm kernel of the chart torus gives a compact open subgroup
containing every compact subgroup of the stabilizer. -/
theorem RegularChart.exists_compactMass (X : RegularChart x)
    (dt : Measure (torus G x)) [dt.IsHaarMeasure] :
    ∃ r : ℝ≥0, 0 < r ∧ HasCompactMass dt r := by
  have := X.isAffineHom
  have := X.maximal.1.smooth
  let J := rationalCommonNormKernel X.T.toGrp
  have hc : IsCompact (J : Set (rationalPoints X.T.toGrp)) :=
    torusNormKernelCompactness F X.T.toGrp X.maximal.1
  have ho : IsOpen (J : Set (rationalPoints X.T.toGrp)) :=
    isOpen_rationalCommonNormKernel X.T.toGrp
  let L := J.map X.points.toMulEquiv.toMonoidHom
  have hc' : IsCompact (L : Set (torus G x)) := hc.image X.points.continuous
  have ho' : IsOpen (L : Set (torus G x)) := X.points.toHomeomorph.isOpenMap _ ho
  have hp := ho'.measure_pos dt ⟨1, L.one_mem⟩
  have hf : dt (L : Set _) < ⊤ := hc'.measure_lt_top
  refine ⟨(dt (L : Set _)).toNNReal, ENNReal.toNNReal_pos hp.ne' hf.ne,
    L, hc', ?_, (ENNReal.coe_toNNReal hf.ne).symm⟩
  intro M hM t ht
  have hle := compactSubgroup_le_rationalCommonNormKernel X.T.toGrp
    (M.map X.points.symm.toMulEquiv.toMonoidHom) (hM.image X.points.symm.continuous)
  exact ⟨X.points.symm t, hle ⟨t, ht, rfl⟩, X.points.apply_symm_apply t⟩

variable [CharZero F] {K : Type u} [Field K] [Algebra F K]
  {C : OrdinaryContext K G G H} {ψ : UnitaryAdditiveCharacter F}
  {P : Kernel G ψ} {Q : Kernel H ψ}

/-- Correspondence via Cartan measures gives equality on rational stabilizers
via the actual diagram. -/
theorem OrdinaryMeasuresCorrespond.map_haar (h : OrdinaryMeasuresCorrespond C P Q y x)
    (hy : Regular H y) (hx : Regular G x) :
    ∃ d : C.Diagram y x, (Q.measures y hy).dh.map
        (d.target.Y.torusMap d.X (d.target.a ≪≫ d.b.symm)) = (P.measures x hx).dh := by
  obtain ⟨d, e, he, _, _, dV, hV, ht, hs⟩ := h
  exact ⟨d, he.map_haar hV ht hs⟩

/-- The two stabilizers have the same strictly positive compact mass. -/
theorem OrdinaryMeasuresCorrespond.compactMass (h : OrdinaryMeasuresCorrespond C P Q y x)
    (hy : Regular H y) (hx : Regular G x) :
    ∃ r : ℝ≥0, 0 < r ∧ HasCompactMass (Q.measures y hy).dh r ∧
      HasCompactMass (P.measures x hx).dh r := by
  obtain ⟨d, hd⟩ := h.map_haar hy hx
  obtain ⟨r, hr, hQ⟩ := d.target.Y.exists_compactMass (Q.measures y hy).dh
  refine ⟨r, hr, hQ, ?_⟩
  rw [← hd]
  exact hQ.map _

end Langlands.Endoscopy.LieTrace
