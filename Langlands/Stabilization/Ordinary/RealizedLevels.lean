import Langlands.Stabilization.Ordinary.Spectral.DiscreteRestriction
import Langlands.Stabilization.Ordinary.Spectral.LevelEnlargement
import Langlands.Stabilization.Ordinary.RealizedTests

/-! # Ordinary transfer tensors at the levels of a central datum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.FiniteTensor
open Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Ordinary.RealizedLevels

universe w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {B : PlaceTests F}

/-- Coordinates of the tests built from levels on the K-group itself: the local
label and component localization of each global component. -/
def coordinates {Z : GlobalCentralTorus G} (Lv : TransferLevels G) (ζ : Z.Character) :
    Coordinates (Lv.tests ζ) G where
  label v := (G.localization v).index
  loc v := (G.localization v).component

variable (C : Coordinates B G) (i : G.Index) {A : CentralDatum F (G.component i).G}

/-- The tensor as a function on the local height domain of one level of a central
datum on the global component `i`. -/
def level (L : A.Level) : B.At L.V →ₗ[ℂ] (localDomain L.V A.Z → ℂ) :=
  LinearMap.pi fun y => C.eval i (ofPlaces F (G.component i).G L.V y.val) L.V

theorem level_apply (L : A.Level) (f : B.At L.V) (y : localDomain L.V A.Z) :
    level C i L f y = C.eval i (ofPlaces F (G.component i).G L.V y.val) L.V f := rfl

theorem level_tprod (L : A.Level) (f : ∀ b : ↥(blocks L.V), B.Local b.val)
    (y : localDomain L.V A.Z) :
    level C i L (PiTensorProduct.tprod ℂ f) y =
      ∏ b : ↥(blocks L.V), C.block i (ofPlaces F (G.component i).G L.V y.val) b.val (f b) :=
  C.eval_tprod i _ L.V f

/-- The coordinates at the places of `V` of an adelic point of the global component
`i`, on the tuple of local components of `i`. -/
def localPoints (V : Finset (Place F)) (x : AdelicGroupPoints F (G.component i).G) :
    G.ComponentPoints V (G.indices V i) :=
  fun v => ((G.localization v.val).component i).atPlace x

omit C in
/-- Agreement with the realization on the local groups: at a point of the local
height domain, the realized tensor is its evaluation at the local coordinates of
the point on the tuple of local components of the global component. -/
theorem level_eq_pointEval {Z : GlobalCentralTorus G} (Lv : TransferLevels G) (ζ : Z.Character)
    (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V)
    (y : localDomain L.V A.Z) :
    level (coordinates Lv ζ) i L f y =
      (RealizedTests.LocalLabels.ofLevels Lv ζ).pointEval harch (G.indices L.V i)
        (localPoints i L.V (ofPlaces F (G.component i).G L.V y.val)) f := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    rw [map_smul, map_smul, Pi.smul_apply, level_tprod, RealizedTests.LocalLabels.pointEval_tprod]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rcases b with ⟨_ | p, hp⟩ <;> rfl
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb]

variable (A) in
/-- The archimedean compact subgroup of the central datum is the product of the
archimedean levels, in the local coordinates of the component. -/
def ArchFits : Prop :=
  ∀ k : InfiniteAdelicGroupPoints F (G.component i).G, k ∈ A.D.K ↔
    ∀ w : NumberField.InfinitePlace F,
      (C.loc (.inl w) i).atPlace (AdelicGroupPoints.ofInfinite F (G.component i).G k) ∈
        (B (.inl w)).K (C.label (.inl w) i)

/-- The level outside its places is the product of the local levels. -/
def OutsideFits (L : A.Level) : Prop :=
  ∀ x : awaySubgroup F (G.component i).G L.V, x ∈ L.K ↔
    ∀ p : FinitePlace F, Sum.inr p ∉ L.V →
      (C.loc (.inr p) i).atPlace x.val ∈ (B (.inr p)).K (C.label (.inr p) i)

section Measures

open MeasureTheory Langlands.QuotientIntegration

attribute [local instance] CentralDatum.invariant CentralDatum.finite

/-- The central subgroup and character on component `i` come from the global
torus. The measure used for projection occurs in a Weil integral formula for
Haar measure on the norm-one group, as for a discrete component. -/
structure Matches (Z : GlobalCentralTorus G) (ζ : Z.Character) (i : G.Index)
    (A : CentralDatum F (G.component i).G) : Prop where
  unitary : ζ.IsUnitary
  image : A.Z = (Z.embedAdeles i).range
  character : ∀ (z : AdelicGroupPoints F Z.Z.toGrp) (hz : Z.embedAdeles i z ∈ A.Z),
    ((A.ζ ⟨Z.embedAdeles i z, hz⟩ : ℂ)) = (ζ.character z : ℂ)
  normOne : ∀ z, Z.embedAdeles i z ∈ AdelicGroupPoints.normOneSubgroup F (G.component i).G ↔
    z ∈ AdelicGroupPoints.normOneSubgroup F Z.Z.toGrp
  rational : ∀ z, Z.embedAdeles i z ∈ AdelicGroupPoints.rationalSubgroup F (G.component i).G ↔
    z ∈ AdelicGroupPoints.rationalSubgroup F Z.Z.toGrp
  measures : ∃ dg : Measure (AdelicGroupPoints.normOneSubgroup F (G.component i).G),
    dg.IsHaarMeasure ∧ ∃ _m : MeasurableSpace (LeftQuotient (kernel A.Z)),
      CompatibleMeasureExists (kernel A.Z) dg A.dz

/-- The measures and the compatibility formula come from the discrete component. -/
theorem matches_component (D : DiscreteSystem.{w} G) (i : G.Index) :
    Matches D.Z D.ζ i (D.component i).A :=
  ⟨D.unitary, D.image i, D.character i, D.normOne i, D.rational i,
    (D.component i).dg, (D.component i).haar, (D.component i).quotientMeasurable,
    (D.component i).dbar, (D.component i).compatible⟩

private theorem compact_nonzero_of_compatible {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H]
    [BorelSpace H] (N : Subgroup H) [MeasurableSpace N] [MeasurableMul N]
    (dg : Measure H) [dg.IsHaarMeasure] (dz : Measure N) [dz.IsMulRightInvariant]
    [MeasurableSpace (LeftQuotient N)] (hc : CompatibleMeasureExists N dg dz)
    (hN : IsClosed (N : Set H)) : ∃ K : Set N, IsCompact K ∧ dz K ≠ 0 := by
  obtain ⟨ν, hν⟩ := hc
  obtain ⟨f, hs, hn, h1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hp : 0 < ∫ x, f x ∂dg :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hs hn h1
  have h := hν.integral_formula (fun x => (f x : ℂ))
    (Complex.continuous_ofReal.comp f.continuous) (hs.comp_left Complex.ofReal_zero)
  rw [integral_complex_ofReal] at h
  obtain ⟨q, hq⟩ := exists_ne_zero_of_integral_ne_zero
    (h.trans_ne (Complex.ofReal_ne_zero.mpr hp.ne'))
  induction q using Quotient.inductionOn with
  | h x =>
    rw [quotientAverage_mk] at hq
    let g := fun z : N => (f (z.val * x) : ℂ)
    have hg : HasCompactSupport g :=
      ((hs.comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.mulRight x)).comp_isClosedEmbedding
        hN.isClosedEmbedding_subtypeVal
    refine ⟨tsupport g, hg, fun hz => hq (integral_eq_zero_of_ae ?_)⟩
    exact ae_iff.mpr (measure_mono_null (subset_tsupport g) hz)

/-- The projection measure is Haar on the central kernel. In particular the
compatibility hypothesis rules out the zero projection measure. -/
theorem Matches.haar {Z : GlobalCentralTorus G} {ζ : Z.Character} {i : G.Index}
    {A : CentralDatum F (G.component i).G} (h : Matches Z ζ i A) : A.dz.IsHaarMeasure := by
  obtain ⟨dg, hdg, m, hc⟩ := h.measures
  have hcl : IsClosed (kernel A.Z : Set (AdelicGroupPoints.normOneSubgroup F (G.component i).G)) :=
    A.closed.preimage continuous_subtype_val
  obtain ⟨K, hK, hpos⟩ := compact_nonzero_of_compatible _ dg _ hc hcl
  have : A.dz.IsMulLeftInvariant := by
    refine ⟨fun z => ?_⟩
    have he : (fun x : kernel A.Z => z * x) = fun x => x * z := by
      funext x
      exact Subtype.ext (Subgroup.mem_center_iff.mp (A.central_kernel z.property) x.val).symm
    rw [he, map_mul_right_eq_self]
  exact { toIsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact K hK hpos }

/-- With full centre and trivial character, a norm-one test with nonnegative
real part and positive real part at the identity can be normalized to project
to the constant one function. -/
theorem Matches.one_mem_range_of_full {Z : GlobalCentralTorus G} {ζ : Z.Character} {i : G.Index}
    {A : CentralDatum F (G.component i).G} (h : Matches Z ζ i A)
    (hfull : A.Z = ⊤) (htriv : A.ζ = 1) (f : A.D.normOne)
    (hn : ∀ z : kernel A.Z, 0 ≤ (f.val z.val).re) (hp : 0 < (f.val 1).re) :
    (1 : domain A.Z → ℂ) ∈ LinearMap.range A.project := by
  have := h.haar
  let g := fun z : kernel A.Z => f.val z.val
  have hcl : IsClosed (kernel A.Z : Set (AdelicGroupPoints.normOneSubgroup F (G.component i).G)) :=
    A.closed.preimage continuous_subtype_val
  have hg : Continuous g := f.val.continuous.comp continuous_subtype_val
  have hs : HasCompactSupport g :=
    f.val.hasCompactSupport.comp_isClosedEmbedding hcl.isClosedEmbedding_subtypeVal
  have hi : Integrable g A.dz := hg.integrable_of_hasCompactSupport hs
  have hpos : 0 < ∫ z, RCLike.re (g z) ∂A.dz :=
    integral_pos_of_integrable_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp hg) hi.re hn hp.ne'
  rw [integral_re hi] at hpos
  have hc : (∫ z, g z ∂A.dz) ≠ 0 := fun he => hpos.ne' (by rw [he, map_zero])
  have hval (x : domain A.Z) : A.project f x = ∫ z, g z ∂A.dz := by
    let a : A.Z := ⟨x.val, hfull.ge (Subgroup.mem_top _)⟩
    have he : ofCentral A.Z a * ofNormOne A.Z 1 = x := Subtype.ext (mul_one x.val)
    rw [A.project_apply, ← he, project_mul, project_normOne, htriv]
    simp [CentralLift.project, g]
  refine ⟨(∫ z, g z ∂A.dz)⁻¹ • f, ?_⟩
  funext x
  rw [map_smul, Pi.smul_apply, hval, smul_eq_mul, inv_mul_cancel₀ hc]
  rfl

end Measures

section Statements

variable (F) (G) (Z : GlobalCentralTorus G) (ζ : Z.Character) (Lv : TransferLevels G)

/-- Realized elementary tensors are tests at every level containing the infinite
places: they are continuous, central and compactly supported modulo the centre on
the local height domain, and their extensions by the outside unit are central
projections of norm-one Hecke tests. -/
def FitsStatement : Prop :=
  ∀ (i : G.Index) (A : CentralDatum F (G.component i).G), Matches Z ζ i A →
    ArchFits (coordinates Lv ζ) i A → ∀ L : A.Level, (∀ w, Sum.inl w ∈ L.V) →
      ∀ f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val,
        level (coordinates Lv ζ) i L (PiTensorProduct.tprod ℂ f) ∈ L.space

/-- Converse coverage: once one level is the product of the local levels outside
its places, the central projection of every norm-one Hecke test is the extension
of a realized tensor at every such level whose places contain a finite set
depending on the test. -/
def CoverageStatement : Prop :=
  ∀ (i : G.Index) (A : CentralDatum F (G.component i).G), Matches Z ζ i A →
    ArchFits (coordinates Lv ζ) i A → (∃ L : A.Level, OutsideFits (coordinates Lv ζ) i L) →
    ∀ f : A.D.normOne, ∃ V₀ : Finset (Place F), ∀ L : A.Level, V₀ ⊆ L.V →
      (∀ w, Sum.inl w ∈ L.V) → OutsideFits (coordinates Lv ζ) i L →
      ∃ t : (Lv.tests ζ).At L.V,
        A.project f = extend L.V A.Z L.K A.ζ (level (coordinates Lv ζ) i L t)

/-- Extension of tensors by the local unit tests at good places agrees with
extension by the outside unit, for levels that are products of the local levels
outside their places. -/
def EnlargementStatement : Prop :=
  ∀ (i : G.Index) (A : CentralDatum F (G.component i).G), Matches Z ζ i A →
    ∀ (L M : A.Level) (h : L.V ⊆ M.V), (∀ w, Sum.inl w ∈ L.V) →
      OutsideFits (coordinates Lv ζ) i L → OutsideFits (coordinates Lv ζ) i M →
      (∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p) →
      ∀ f : (Lv.tests ζ).At L.V,
        extend M.V A.Z M.K A.ζ (level (coordinates Lv ζ) i M
            (transition (Lv.tests ζ).unit (blocks_mono h) f)) =
          extend L.V A.Z L.K A.ζ (level (coordinates Lv ζ) i L f)

/-- For levels that are integral and good outside a finite set containing the
infinite places, every larger finite set of places carries a level that is the
product of the local levels outside it. -/
def LevelsStatement : Prop :=
  ∀ E : Finset (Place F), (∀ w, Sum.inl w ∈ E) → Lv.IntegralOutside E →
    (∀ p : FinitePlace F, Sum.inr p ∉ E → (Lv.tests ζ).Good p) →
    ∀ (i : G.Index) (A : CentralDatum F (G.component i).G), Matches Z ζ i A →
      ∀ V : Finset (Place F), E ⊆ V →
        ∃ L : A.Level, L.V = V ∧ OutsideFits (coordinates Lv ζ) i L

end Statements

section Realization

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G} {i : G.Index}
  {A : CentralDatum F (G.component i).G}

/-- Every realized tensor is a test at a level containing the infinite places. -/
theorem level_mem (hF : FitsStatement F G Z ζ Lv) (hA : Matches Z ζ i A)
    (hK : ArchFits (coordinates Lv ζ) i A) (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V)
    (f : (Lv.tests ζ).At L.V) : level (coordinates Lv ζ) i L f ∈ L.space := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    rw [map_smul]
    exact Submodule.smul_mem _ r (hF i A hA hK L harch g)
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- The realization of ordinary transfer tensors in the tests of a level. -/
def realize (hF : FitsStatement F G Z ζ Lv) (hA : Matches Z ζ i A)
    (hK : ArchFits (coordinates Lv ζ) i A) (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) :
    (Lv.tests ζ).At L.V →ₗ[ℂ] L.space :=
  (level (coordinates Lv ζ) i L).codRestrict _ (level_mem hF hA hK L harch)

variable (hF : FitsStatement F G Z ζ Lv) (hA : Matches Z ζ i A)
  (hK : ArchFits (coordinates Lv ζ) i A)

theorem realize_apply (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V) :
    (realize hF hA hK L harch f).val = level (coordinates Lv ζ) i L f := rfl

/-- On an elementary tensor the realization multiplies the joint value at infinity
by the values of the finite factors. -/
theorem realize_tprod (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V)
    (f : ∀ b : ↥(blocks L.V), (Lv.tests ζ).Local b.val) (y : localDomain L.V A.Z) :
    (realize hF hA hK L harch (PiTensorProduct.tprod ℂ f)).val y =
      ∏ b : ↥(blocks L.V), (coordinates Lv ζ).block i
        (ofPlaces F (G.component i).G L.V y.val) b.val (f b) :=
  level_tprod _ i L f y

theorem adelic_realize (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V) :
    (L.adelic (realize hF hA hK L harch f)).val =
      extend L.V A.Z L.K A.ζ (level (coordinates Lv ζ) i L f) := rfl

/-- Tensor extension by the local units is compatible with extension by the
outside unit. -/
theorem adelic_transition (hE : EnlargementStatement F G Z ζ Lv) {L M : A.Level}
    (h : L.V ⊆ M.V) (harch : ∀ w, Sum.inl w ∈ L.V) (hL : OutsideFits (coordinates Lv ζ) i L)
    (hM : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At L.V) :
    (M.adelic (realize hF hA hK M (fun w => h (harch w))
        (transition (Lv.tests ζ).unit (blocks_mono h) f))).val =
      (L.adelic (realize hF hA hK L harch f)).val :=
  hE i A hA L M h harch hL hM hg f

/-- Tensor extension by the local units is compatible with the common section. -/
theorem lift_transition (hE : EnlargementStatement F G Z ζ Lv) {L M : A.Level}
    (h : L.V ⊆ M.V) (harch : ∀ w, Sum.inl w ∈ L.V) (hL : OutsideFits (coordinates Lv ζ) i L)
    (hM : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At L.V) :
    M.lift (realize hF hA hK M (fun w => h (harch w))
        (transition (Lv.tests ζ).unit (blocks_mono h) f)) =
      L.lift (realize hF hA hK L harch f) :=
  M.lift_eq L (adelic_transition hF hA hK hE h harch hL hM hg f)

/-- Coverage of finitely many norm-one Hecke tests at one common level containing
a prescribed finite set of places. -/
theorem covers_finite (hC : CoverageStatement F G Z ζ Lv) {E : Finset (Place F)}
    (hE : ∀ w, Sum.inl w ∈ E)
    (hV : ∀ V : Finset (Place F), E ⊆ V →
      ∃ L : A.Level, L.V = V ∧ OutsideFits (coordinates Lv ζ) i L)
    {J : Type*} [Fintype J] (f : J → A.D.normOne) :
    ∃ (L : A.Level) (hL : E ⊆ L.V), OutsideFits (coordinates Lv ζ) i L ∧
      ∀ j, ∃ g : L.space, g ∈ (realize hF hA hK L (fun w => hL (hE w))).range ∧
        A.project (f j) = (L.adelic g).val := by
  obtain ⟨L₀, -, h₀⟩ := hV E subset_rfl
  choose V₀ hV₀ using fun j => hC i A hA hK ⟨L₀, h₀⟩ (f j)
  obtain ⟨L, hLV, hL⟩ := hV (E ∪ Finset.univ.biUnion V₀) Finset.subset_union_left
  have hEL : E ⊆ L.V := hLV ▸ Finset.subset_union_left
  refine ⟨L, hEL, hL, fun j => ?_⟩
  have hj : V₀ j ⊆ L.V := hLV ▸ (Finset.subset_biUnion_of_mem V₀ (Finset.mem_univ j)).trans
    Finset.subset_union_right
  obtain ⟨t, ht⟩ := hV₀ j L hj (fun w => hEL (hE w)) hL
  exact ⟨realize hF hA hK L (fun w => hEL (hE w)) t, ⟨t, rfl⟩, ht⟩

/-- Coverage of one norm-one Hecke test past a prescribed finite set of places. -/
theorem covers (hC : CoverageStatement F G Z ζ Lv) {E : Finset (Place F)}
    (hE : ∀ w, Sum.inl w ∈ E)
    (hV : ∀ V : Finset (Place F), E ⊆ V →
      ∃ L : A.Level, L.V = V ∧ OutsideFits (coordinates Lv ζ) i L)
    (f : A.D.normOne) :
    ∃ (L : A.Level) (hL : E ⊆ L.V), OutsideFits (coordinates Lv ζ) i L ∧
      ∃ g : L.space, g ∈ (realize hF hA hK L (fun w => hL (hE w))).range ∧
        A.project f = (L.adelic g).val := by
  obtain ⟨L, hL, ho, h⟩ := covers_finite hF hA hK hC hE hV (fun _ : Unit => f)
  exact ⟨L, hL, ho, h ()⟩

end Realization

/-- On a discrete system, realized tensors fit every level, in the sense used by
the spectral restrictions. -/
theorem fits (D : DiscreteSystem.{w} G) {Lv : TransferLevels G}
    (hF : FitsStatement F G D.Z D.ζ Lv)
    (hK : ∀ j, ArchFits (coordinates Lv D.ζ) j (D.component j).A) (L : D.Level) :
    (coordinates Lv D.ζ).Fits L L.V := by
  refine Coordinates.fits_of_tprod rfl fun j f => ?_
  have key : ∀ (V : Finset (Place F)) (hV : (L.test j).V = V)
      (f : ∀ b : ↥(blocks V), (Lv.tests D.ζ).Local b.val),
      (coordinates Lv D.ζ).restrict L V j (PiTensorProduct.tprod ℂ f) ∈ (L.test j).space := by
    intro V hV f
    subst hV
    exact hF j _ (matches_component D j) (hK j) (L.test j)
      (fun w => by rw [L.places j]; exact L.arch w) f
  exact key L.V (L.places j) f

end Langlands.Stabilization.Ordinary.RealizedLevels
