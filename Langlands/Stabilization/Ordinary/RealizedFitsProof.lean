import Langlands.TraceFormula.Ordinary.SplitProjection
import Langlands.TraceFormula.Ordinary.LevelHaar
import Langlands.Stabilization.Ordinary.RealizedDomains
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.Stabilization.Geometric.CentralCharacterConventionProof
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.Stabilization.Ordinary.RealizedEnlargement

/-! # Norm-one Hecke lifts of realized ordinary transfer tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj Classical Pointwise ContDiff Manifold Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.RealizedTests
open NumberField.InfinitePlace.Completion

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G} {i : G.Index}
  {A : CentralDatum F (G.component i).G} {V : Finset (Place F)}

local notation "J" => Component.G (MultipleGroup.component (KFamily.toMultipleGroup (GlobalKGroup.toKFamily G)) i)
local notation "X" => AdelicGroupPoints F J
local notation "M" => InfiniteAdelicGroupPoints F J
local notation "Xf" => FiniteAdelicGroupPoints F J
local notation "π₁" => infinite F J
local notation "π₂" => AdelicGroupPoints.finite F J

section Infinity

open GaloisPointComparison

private theorem smooth_at_infinity {C : Component F} (w : NumberField.InfinitePlace F)
    {D : Component (AtPlace F (.inl w))} (l : ComponentLocalization C D)
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
    [ChartedSpace E P] (p : P → InfiniteAdelicGroupPoints F C.G)
    (hp : C.G.CoordinateSmooth (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
      (B := NumberField.mixedEmbedding.mixedSpace F)
      (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom 𝓘(ℝ, E) p) :
    D.G.CoordinateSmooth (CommAlgCat.of w.Completion w.Completion) (extensionEmbedding w)
      𝓘(ℝ, E) (fun x => rationalCoeffEquiv w.Completion D.G
        (l.atPlace (ofInfinite F C.G (p x)))) := by
  let q (x : P) := InfiniteAdelicGroupPoints.atPlace F C.G w (p x)
  have hq : C.G.CoordinateSmooth (CommAlgCat.of F w.Completion) (extensionEmbedding w)
      𝓘(ℝ, E) q := by
    have h := (InfiniteAdelicGroupPoints.coordinateSmooth_iff_completions F C.G 𝓘(ℝ, E) p).mp hp
    rcases w.isReal_or_isComplex with hw | hw
    · intro a
      apply (Complex.ofRealCLM.contDiff.contMDiff.comp (h.1 ⟨w, hw⟩ a)).congr
      intro x
      exact (extensionEmbeddingOfIsReal_apply hw _).symm
    · exact h.2 ⟨w, hw⟩
  have hbc := (coordinateSmooth_baseChange_iff F w.Completion w.Completion C.G
    (extensionEmbedding w) 𝓘(ℝ, E) q).mpr hq
  have he (x : P) : rationalCoeffEquiv w.Completion D.G (l.atPlace (ofInfinite F C.G (p x))) =
      affinePointsBaseChangeMulEquiv F w.Completion w.Completion C.G (q x) ≫ l.iso.hom.hom.hom := by
    have hq' : atInfinitePlace F C.G w (ofInfinite F C.G (p x)) = q x := by
      rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite]
    let e := baseChangeCoeffEquiv F w.Completion C.G
    change rationalCoeffEquiv w.Completion D.G
      (rationalPoints.map l.iso.hom (e.symm (atInfinitePlace F C.G w
        (ofInfinite F C.G (p x))))) = _
    rw [hq']
    refine (rationalCoeffEquiv_map (AtPlace F (.inl w)) l.iso.hom (e.symm (q x))).trans ?_
    rw [rationalCoeffEquiv_eq]
    have h := baseChangeCoeffEquiv_eq_affineBaseChange F w.Completion C.G (e.symm (q x))
    rw [show baseChangeCoeffEquiv F w.Completion C.G (e.symm (q x)) = q x from
      e.apply_symm_apply _] at h
    have h' := (MulEquiv.eq_symm_apply _).mp h
    exact congrArg (fun t => t ≫ l.iso.hom.hom.hom) h'.symm
  simp_rw [he]
  exact hbc.postcomp (G' := D.G) l.iso.hom.hom.hom

variable (i) in
private def archPart (f : (Lv.tests ζ).infinite.Test) (x : M) : ℂ :=
  (coordinates Lv ζ).joint i (ofInfinite F J x) f

variable (i) in
private theorem archPart_smooth (f : (Lv.tests ζ).infinite.Test) :
    archPart (Lv := Lv) (ζ := ζ) i f ∈ InfinitePlotSmoothFunctions F J := by
  intro E _ _ P _ _ p hp
  let j : (Lv.tests ζ).infinite.Label := fun w => (G.localization (.inl w)).index i
  exact (f j).property.1 E P
    (fun x w => ((G.localization (.inl w)).component i).atPlace (ofInfinite F J (p x)))
    (fun w => smooth_at_infinity w ((G.localization (.inl w)).component i) p hp)

variable (i) in
private theorem archPart_continuous (f : (Lv.tests ζ).infinite.Test) :
    Continuous (archPart (Lv := Lv) (ζ := ζ) i f) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F J (G.component i).reductive.smoothDimension_spec
  exact ((InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff F J
    (G.component i).reductive.smoothDimension_spec _).mp
      (archPart_smooth (Lv := Lv) (ζ := ζ) i f)).continuous

/-- Evaluation on a finite-dimensional space of translates gives an element of
its dual, so all coefficient functions belong to one finite-dimensional space. -/
private theorem coefficient_bound {Y K : Type} (u : K → Y → ℂ)
    (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W] (hu : ∀ k, u k ∈ W) :
    ∃ U : Submodule ℂ (K → ℂ), FiniteDimensional ℂ U ∧ ∀ y, (fun k => u k y) ∈ U := by
  let L : Module.Dual ℂ W →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun a k => a ⟨u k, hu k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨L.range, inferInstance, fun y => ⟨(LinearMap.proj y).comp W.subtype, rfl⟩⟩

private theorem archPart_bound (hK : ArchFits (coordinates Lv ζ) i A) (f : (Lv.tests ζ).infinite.Test) :
    ∃ W : Submodule ℂ (A.D.K → ℂ), FiniteDimensional ℂ W ∧ ∀ x : M,
      (fun k : A.D.K => archPart (Lv := Lv) (ζ := ζ) i f (k.val⁻¹ * x)) ∈ W ∧
      (fun k : A.D.K => archPart (Lv := Lv) (ζ := ζ) i f (x * k.val)) ∈ W := by
  let j : (Lv.tests ζ).infinite.Label := fun w => (G.localization (.inl w)).index i
  let e : M →* (Lv.tests ζ).infinite.Points j := MonoidHom.pi fun w =>
    (((G.localization (.inl w)).component i).atPlace).comp (ofInfinite F J).toMonoidHom
  let t (k : A.D.K) : (Lv.tests ζ).infinite.level j :=
    ⟨e k.val, fun w _ => (hK k.val).mp k.property w⟩
  obtain ⟨U, hU, hu⟩ := (f j).property.2.1
  obtain ⟨W₁, hw₁, hl⟩ := coefficient_bound
    (fun k : A.D.K => fun y => (f j).val ((t k⁻¹).val * y * (1 : (Lv.tests ζ).infinite.level j).val))
    U (fun k => hu (t k⁻¹) 1)
  obtain ⟨W₂, hw₂, hr⟩ := coefficient_bound
    (fun k : A.D.K => fun y => (f j).val ((1 : (Lv.tests ζ).infinite.level j).val * y * (t k).val))
    U (fun k => hu 1 (t k))
  refine ⟨W₁ ⊔ W₂, inferInstance, fun x => ⟨Submodule.mem_sup_left ?_, Submodule.mem_sup_right ?_⟩⟩
  · change (fun k : A.D.K => (f j).val (e (k.val⁻¹ * x))) ∈ W₁
    simpa only [t, Subgroup.coe_one, mul_one, Subgroup.coe_inv, map_mul] using hl (e x)
  · change (fun k : A.D.K => (f j).val (e (x * k.val))) ∈ W₂
    simpa only [t, Subgroup.coe_one, one_mul, map_mul] using hr (e x)

end Infinity

section LocalCentre

private def insertTorus (V : Finset (Place F)) (z : Z.Points V) : AdelicGroupPoints F Z.Z.toGrp :=
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  ofPlaces F Z.Z.toGrp V (fun v => Z.toPlacePoints v.val (z v))

variable (i) in
private theorem insertTorus_embed (z : Z.Points V) :
    ofPlaces F J V (pointsEquiv G V i (Z.embedAt V (G.indices V i) z)) =
      Z.embedAdeles i (insertTorus V z) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  apply ext_atPlace F J
  intro v
  change _ = atPlace F J v (AdelicGroupPoints.map F Z.Z.toGrp J (Z.embed i)
    (ofPlaces F Z.Z.toGrp V (fun u => Z.toPlacePoints u.val (z u))))
  rw [atPlace_map]
  by_cases hv : v ∈ V
  · rw [atPlace_ofPlaces F J V ⟨v, hv⟩, atPlace_ofPlaces F Z.Z.toGrp V ⟨v, hv⟩]
    exact (centralHeight Z).1 i v (z ⟨v, hv⟩)
  · rw [atPlace_ofPlaces_of_notMem F J V hv, atPlace_ofPlaces_of_notMem F Z.Z.toGrp V hv, map_one]

private theorem localCenter_lift (hA : Matches Z ζ i A) (y : localCenter V A.Z) :
    ∃ z : Z.Points V, pointsEquiv G V i (Z.embedAt V (G.indices V i) z) = y.val ∧
      (ζ.onPlaces V z : ℂ) = (A.ζ (localInclusion V A.Z y) : ℂ) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  have hy : ofPlaces F J V y.val ∈ (Z.embedAdeles i).range := hA.image.le
    (show ofPlaces F J V y.val ∈ A.Z from y.property)
  obtain ⟨t, ht⟩ := hy
  choose z hz using fun v : V => Z.toPlacePoints_surjective v.val (atPlace F Z.Z.toGrp v.val t)
  have he : pointsEquiv G V i (Z.embedAt V (G.indices V i) z) = y.val := by
    funext v
    have h := congrArg (atPlace F J v.val) ht
    change atPlace F J v.val (AdelicGroupPoints.map F Z.Z.toGrp J (Z.embed i) t) = _ at h
    rw [atPlace_map, atPlace_ofPlaces F J V v] at h
    exact ((centralHeight Z).1 i v.val (z v)).trans (by rw [hz v]; exact h)
  have hzy := insertTorus_embed i z
  rw [he] at hzy
  have hm : Z.embedAdeles i (insertTorus V z) ∈ A.Z := by rw [← hzy]; exact y.property
  refine ⟨z, he, ?_⟩
  have hχ : ζ.character (insertTorus V z) = ζ.onPlaces V z := character_ofPlaces ζ V z
  rw [← hχ, ← hA.character _ hm]
  exact congrArg (fun a : A.Z => (A.ζ a : ℂ)) (Subtype.ext hzy.symm)

private theorem level_equivariant (hA : Matches Z ζ i A) (L : A.Level)
    (ha : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V) :
    IsEquivariant _ L.character (level (coordinates Lv ζ) i L f) := by
  intro z x
  obtain ⟨t, ht, hc⟩ := localCenter_lift hA (V := L.V) ⟨z.val.val, z.property⟩
  change pointsEquiv G L.V i (Z.embedAt L.V (G.indices L.V i) t) = z.val.val at ht
  have he : (pointsEquiv G L.V i).symm (z.val * x).val = Z.embedAt L.V (G.indices L.V i) t *
      (pointsEquiv G L.V i).symm x.val := by
    rw [Subgroup.coe_mul, map_mul, ← ht, MulEquiv.symm_apply_apply]
  rw [level_eq_pointEval i Lv ζ L ha, level_eq_pointEval i Lv ζ L ha]
  change (LocalLabels.ofLevels Lv ζ).pointEval ha (G.indices L.V i)
    ((pointsEquiv G L.V i).symm (z.val * x).val) f = _
  rw [he, LocalLabels.pointEval_central, hc]
  rfl

end LocalCentre

section Supports

private theorem level_support (hA : Matches Z ζ i A) (L : A.Level)
    (ha : ∀ w, Sum.inl w ∈ L.V) (f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val) :
    HasCompactSupportModulo ((localCenter L.V A.Z).subgroupOf (localDomain L.V A.Z))
      (level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f)) := by
  let j := G.indices L.V i
  let P := PlacesPoints F J L.V
  let R := localDomain L.V A.Z
  let S := (localCenter L.V A.Z).subgroupOf R
  let e := pointsEquiv G L.V i
  let lab : (Lv.tests ζ).infinite.Label := fun w => (G.localization (.inl w)).index i
  let g := f ⟨none, none_mem_blocks L.V⟩ lab
  let k (p : ↥L.V.toRight) := (G.localization (.inr p.val)).index i
  let u (p : ↥L.V.toRight) := f ⟨some p.val,
    (some_mem_blocks L.V p.val).mpr (Finset.mem_toRight.mp p.property)⟩ (k p)
  obtain ⟨C, hC, hs⟩ := g.property.2.2.2
  choose D hD ht using fun p : ↥L.V.toRight => (u p).property.2.2
  let E := fun p : ↥L.V.toRight => ((Lv.tests ζ (.inr p.val)).C (k p)).points
  let join : (Lv.tests ζ).infinite.Points lab × (∀ p, E p) → G.ComponentPoints L.V j := fun y v =>
    match v with
    | ⟨.inl w, _⟩ => y.1 w
    | ⟨.inr p, hp⟩ => y.2 ⟨p, Finset.mem_toRight.mpr hp⟩
  have hc : Continuous join := by
    apply continuous_pi
    rintro ⟨w | p, hp⟩
    · exact (continuous_apply w).comp continuous_fst
    · exact (continuous_apply (⟨p, Finset.mem_toRight.mpr hp⟩ : ↥L.V.toRight)).comp continuous_snd
  have he : Continuous e := continuous_pi fun v =>
    ((G.localization v.val).component i).continuous_toPlacePoints.comp (continuous_apply v)
  let U := (e ∘ join) '' (C ×ˢ Set.univ.pi D)
  have hu : IsCompact U := (hC.prod (isCompact_univ_pi hD)).image (he.comp hc)
  have hd : IsClosed (domain A.Z : Set X) := by
    rw [hA.image]
    exact closed_domain_map Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (Z.embed i)
  have hR : IsClosed (R : Set P) := hd.preimage (ofPlaces F J L.V).continuous
  have hS : IsClosed (S : Set R) :=
    (A.closed.preimage (ofPlaces F J L.V).continuous).preimage continuous_subtype_val
  have hu' := hR.isClosedEmbedding_subtypeVal.isCompact_preimage hu
  refine ⟨_, hu', closure_minimal ?_ (hS.mul_right_of_isCompact hu')⟩
  intro x hx
  let y := e.symm x.val
  let y₁ : (Lv.tests ζ).infinite.Points lab := fun w => y ⟨.inl w, ha w⟩
  let y₂ : ∀ p, E p := fun p => y ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩
  have hn : g.val y₁ * (∏ p : ↥L.V.toRight, (u p).val (y₂ p)) ≠ 0 := by
    change level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f) x ≠ 0 at hx
    rw [level_tprod, LocalLabels.prod_blocks] at hx
    exact hx
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨z, hz⟩ := hs y₁ h₁
  choose t htu using fun p => ht p (y₂ p) (Finset.prod_ne_zero_iff.mp h₂ p (Finset.mem_univ p))
  let a : Z.Points L.V := fun v => match v with
    | ⟨.inl w, _⟩ => z w
    | ⟨.inr p, hp⟩ => t ⟨p, Finset.mem_toRight.mpr hp⟩
  let b := e (Z.embedAt L.V j a)
  have hb : b ∈ localCenter L.V A.Z := by
    change ofPlaces F J L.V (pointsEquiv G L.V i (Z.embedAt L.V (G.indices L.V i) a)) ∈ A.Z
    rw [insertTorus_embed, hA.image]
    exact ⟨insertTorus L.V a, rfl⟩
  let c : R := ⟨b, localCenter_le L.V A.Z hb⟩
  refine ⟨c⁻¹, S.inv_mem (show c ∈ S from hb), c * x, ?_, inv_mul_cancel_left c x⟩
  let s : ∀ p, E p := fun p => ((Lv.tests ζ) (.inr p.val)).embed (k p) (t p) * y₂ p
  refine ⟨((Lv.tests ζ).infinite.translate lab z y₁, s), ⟨hz, fun p _ => htu p⟩, ?_⟩
  have hjoin : join ((Lv.tests ζ).infinite.translate lab z y₁, s) = Z.embedAt L.V j a * y := by
    funext v
    rcases v with ⟨w | p, hp⟩ <;> rfl
  change e (join _) = e (Z.embedAt L.V j a) * x.val
  rw [hjoin, map_mul, show e y = x.val from e.apply_symm_apply x.val]

end Supports

section Product

private theorem finite_coordinate (p : FinitePlace F) (x : X) :
    atPlace F J (.inr p) (ofFinite F J (π₂ x)) = atPlace F J (.inr p) x := by
  change atFinitePlace F J p _ = atFinitePlace F J p x
  rw [atFinitePlace_eq_finite, finite_ofFinite, atFinitePlace_eq_finite]

private theorem infinite_coordinate (w : NumberField.InfinitePlace F) (x : X) :
    atPlace F J (.inl w) (ofInfinite F J (π₁ x)) = atPlace F J (.inl w) x := by
  change atInfinitePlace F J w _ = atInfinitePlace F J w x
  rw [atInfinitePlace_eq_atPlace_infinite, infinite_ofInfinite, atInfinitePlace_eq_atPlace_infinite]

private theorem localize_continuous {v : Place F} (C : Component F) {D : Component (AtPlace F v)}
    (l : ComponentLocalization C D) : Continuous l.atPlace := by
  refine (l.continuous_placeEquiv_symm.comp (atPlace F C.G v).continuous).congr fun x => ?_
  apply l.placeEquiv.injective
  exact (l.placeEquiv.apply_symm_apply _).trans (toPlacePoints_atPlace l x).symm

variable (i) in
private def finitePart (V : Finset (Place F))
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val) (y : Xf) : ℂ :=
  ∏ p : ↥V.toRight, (coordinates Lv ζ).block i (ofFinite F J y) (some p.val)
    (f ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩)

variable (i) in
private theorem finitePart_lc (V : Finset (Place F))
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val) :
    IsLocallyConstant (finitePart (Lv := Lv) (ζ := ζ) i V f) := by
  let u (p : ↥V.toRight) (y : Xf) := (coordinates Lv ζ).block i (ofFinite F J y) (some p.val)
    (f ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩)
  have hu (p : ↥V.toRight) : IsLocallyConstant (u p) := by
    let l := (G.localization (.inr p.val)).component i
    let g := f ⟨some p.val, (some_mem_blocks V p.val).mpr (Finset.mem_toRight.mp p.property)⟩
      ((G.localization (.inr p.val)).index i)
    have hg : IsLocallyConstant g.val := g.property.1
    exact hg.comp_continuous ((localize_continuous (G.component i) l).comp (ofFinite F J).continuous)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ p, u p y = u p x :=
    eventually_all.mpr fun p => (IsLocallyConstant.iff_eventually_eq _).mp (hu p) x
  filter_upwards [h] with y hy
  exact Finset.prod_congr rfl fun p _ => hy p

private theorem factor_level (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V)
    (f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val) (x : X)
    (h : atPlaces F J L.V x ∈ localDomain L.V A.Z) :
    level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f) ⟨_, h⟩ =
      archPart (Lv := Lv) (ζ := ζ) i (f ⟨none, none_mem_blocks L.V⟩) (π₁ x) *
      finitePart (Lv := Lv) (ζ := ζ) i L.V f (π₂ x) := by
  rw [level_tprod, LocalLabels.prod_blocks]
  let y := ofPlaces F J L.V (atPlaces F J L.V x)
  have hinf (w : NumberField.InfinitePlace F) :
      ((G.localization (.inl w)).component i).atPlace y =
        ((G.localization (.inl w)).component i).atPlace (ofInfinite F J (π₁ x)) := by
    apply toPlacePoints_injective
    rw [toPlacePoints_atPlace, toPlacePoints_atPlace, infinite_coordinate]
    exact atPlace_ofPlaces F J L.V ⟨.inl w, ha w⟩ _
  have hfin (p : ↥L.V.toRight) :
      ((G.localization (.inr p.val)).component i).atPlace y =
        ((G.localization (.inr p.val)).component i).atPlace (ofFinite F J (π₂ x)) := by
    apply toPlacePoints_injective
    rw [toPlacePoints_atPlace, toPlacePoints_atPlace, finite_coordinate]
    exact atPlace_ofPlaces F J L.V ⟨.inr p.val, Finset.mem_toRight.mp p.property⟩ _
  apply congrArg₂ (· * ·)
  · exact congrArg (f ⟨none, none_mem_blocks L.V⟩ (fun w => (G.localization (.inl w)).index i)).val
      (funext hinf)
  · refine Finset.prod_congr rfl fun p _ => ?_
    exact congrArg (f ⟨some p.val, (some_mem_blocks L.V p.val).mpr (Finset.mem_toRight.mp p.property)⟩
      ((G.localization (.inr p.val)).index i)).val (hfin p)

private theorem level_continuous (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V)
    (f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val) :
    Continuous (level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f)) := by
  have h := ((archPart_continuous (Lv := Lv) (ζ := ζ) i (f ⟨none, none_mem_blocks L.V⟩)).comp
    (π₁).continuous).mul ((finitePart_lc (Lv := Lv) (ζ := ζ) i L.V f).continuous.comp
      (π₂).continuous)
  refine (h.comp ((ofPlaces F J L.V).continuous.comp continuous_subtype_val)).congr fun y => ?_
  let x := ofPlaces F J L.V y.val
  have he : atPlaces F J L.V x = y.val := atPlaces_ofPlaces F J L.V y.val
  have hy : atPlaces F J L.V x ∈ localDomain L.V A.Z := by rw [he]; exact y.property
  refine (factor_level (Lv := Lv) (ζ := ζ) L ha f x hy).symm.trans ?_
  exact congrArg (level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f)) (Subtype.ext he)

private def outside (L : A.Level) (x : X) : ℂ :=
  awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z)) (awayPart F J L.V x)

private theorem outside_lc (L : A.Level) : IsLocallyConstant (outside L) := by
  have ho := isLocallyConstant_awayUnit (K := L.K) (ζ := A.ζ.comp (awayInclusion L.V A.Z))
    (awayCenter_central L.V A.Z A.central) L.unramified L.isOpen
  exact ho.comp_continuous (placesDecomposition F J L.V).symm.continuous.snd

private theorem outside_finite (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V) (x : X) :
    outside L (ofFinite F J (π₂ x)) = outside L x := by
  have he : awayPart F J L.V (ofFinite F J (π₂ x)) = awayPart F J L.V x := by
    apply Subtype.ext
    apply ext_atPlace F J
    intro v
    by_cases hv : v ∈ L.V
    · rw [(mem_awaySubgroup F J L.V).mp (awayPart F J L.V (ofFinite F J (π₂ x))).property v hv,
        (mem_awaySubgroup F J L.V).mp (awayPart F J L.V x).property v hv]
    rw [atPlace_awayPart_of_notMem F J L.V hv, atPlace_awayPart_of_notMem F J L.V hv]
    rcases v with w | p
    · exact (hv (ha w)).elim
    exact finite_coordinate p x
  unfold outside
  rw [he]

private theorem factor_extend (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V)
    (f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val) (x : domain A.Z) :
    extend L.V A.Z L.K A.ζ (level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f)) x =
    archPart (Lv := Lv) (ζ := ζ) i (f ⟨none, none_mem_blocks L.V⟩) (π₁ x.val) *
      (finitePart (Lv := Lv) (ζ := ζ) i L.V f (π₂ x.val) * outside L (ofFinite F J (π₂ x.val))) := by
  rw [extend_apply, outside_finite L ha, ← mul_assoc]
  by_cases h : outside L x.val = 0
  · unfold outside at h ⊢
    simp only [h, mul_zero]
  unfold outside at h ⊢
  have hx : atPlaces F J L.V x.val ∈ localDomain L.V A.Z :=
    fst_mem_heightSubgroup (K := L.K) (fun _ hk => awayHeight_eq_one_of_compact F J L.V L.K
      L.compact hk) (awayCenter_mem L.V A.Z) ((productEquiv L.V A.Z).symm x).property
        (mem_mul_of_awayUnit_ne_zero h)
  rw [extendByZero_of_mem _ hx, factor_level (Lv := Lv) (ζ := ζ) L ha f x.val hx]

end Product

/-- Every realized ordinary elementary tensor at a level containing all infinite
places is a projected Hecke test at that level. -/
theorem fitsStatement (F : Type) [Field F] [NumberField F] (G : GlobalKGroup F)
    (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G) :
    FitsStatement F G Z ζ Lv := by
  intro i A hA hK L ha f
  rw [CentralDatum.Level.mem_space]
  have hl : level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f) ∈
      continuousTestSubmodule _ L.character :=
    ⟨level_continuous (Lv := Lv) (ζ := ζ) L ha f,
      level_equivariant (Lv := Lv) hA L ha _, level_support (Lv := Lv) hA L ha f⟩
  refine ⟨hl, ?_⟩
  have hφ := extend_mem L.V A.Z L.K A.ζ L.compact L.isOpen L.unramified A.central A.closed L.split hl
  have hd : IsClosed (domain A.Z : Set (AdelicGroupPoints F (G.component i).G)) := by
    rw [hA.image]
    exact closed_domain_map Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (Z.embed i)
  obtain ⟨W, hW, hw⟩ := archPart_bound hK (f ⟨none, none_mem_blocks L.V⟩)
  exact A.exists_project_of_product (G.component i).reductive.smoothDimension_spec hd hA.haar _ hφ
    (archPart_smooth (Lv := Lv) (ζ := ζ) i (f ⟨none, none_mem_blocks L.V⟩))
    ((finitePart_lc (Lv := Lv) (ζ := ζ) i L.V f).comp₂
      ((outside_lc L).comp_continuous (ofFinite F (G.component i).G).continuous) (· * ·))
    W hw (factor_extend (Lv := Lv) (ζ := ζ) L ha f)

end Langlands.Stabilization.Ordinary.RealizedLevels
