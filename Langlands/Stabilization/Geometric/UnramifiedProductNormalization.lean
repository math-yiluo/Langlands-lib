import Langlands.Stabilization.Geometric.UnramifiedTensorMeasures

/-! # Proportionality of the joint orbital measure to a product -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary.RationalTest
open MeasureTheory Topology TopologicalSpace
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open OrbitalLift

theorem OrbitalLift.QuotientMeasure.sigmaFinite_image {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {x : H}
    (m : QuotientMeasure x) (hc : ConjugacyMeasureStatement.{u}) : SigmaFinite m.image := by
  let K := twistedCentralizer (MonoidHom.id _) x
  let := borel (LeftQuotient K)
  have : m.ν.Regular := m.regular
  have : SigmaCompactSpace (LeftQuotient K) := by
    apply isSigmaCompact_univ_iff.mp
    rw [← Set.range_eq_univ.mpr (Quotient.mk_surjective (s := QuotientGroup.rightRel K))]
    exact isSigmaCompact_range continuous_quot_mk
  have : SigmaFinite m.ν := inferInstance
  exact (m.orbit_embedding hc).sigmaFinite_map

namespace ConjugacyInvariant

variable {H L : Type u} [Group H] [Group L]
    [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [TopologicalSpace L] [IsTopologicalGroup L] [SecondCountableTopology L]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace L] [BorelSpace L]
    {μ : Measure H} {ν : Measure L}

omit [SecondCountableTopology H] [SecondCountableTopology L] in
theorem prod [SFinite ν] (h : ConjugacyInvariant μ) (k : ConjugacyInvariant ν) :
    ConjugacyInvariant (μ.prod ν) := by
  intro g
  let f := fun a : H => g.1⁻¹ * a * g.1
  let t := fun b : L => g.2⁻¹ * b * g.2
  have hf : Measurable f := ((continuous_const.mul continuous_id).mul_const g.1).measurable
  have ht : Measurable t := ((continuous_const.mul continuous_id).mul_const g.2).measurable
  change (μ.prod ν).map (Prod.map f t) = _
  rw [← Measure.map_prod_map _ _ hf ht,show μ.map f = μ from h g.1,
    show ν.map t = ν from k g.2]

variable [T2Space H] [T2Space L] [LocallyCompactSpace H] [LocallyCompactSpace L]
    [SigmaFinite μ] [SigmaFinite ν]

theorem proportional_prod (hc : ConjugacyMeasureStatement.{u}) (x : H) (y : L)
    (ρ : Measure (H × L)) [SigmaFinite ρ] (hρ : ConjugacyInvariant ρ)
    (hr : ∀ᵐ a ∂ρ, IsConj (x,y) a) (h : ConjugacyInvariant μ) (k : ConjugacyInvariant ν)
    (hm : μ ≠ 0) (hn : ν ≠ 0) (ha : ∀ᵐ a ∂μ, IsConj x a) (hb : ∀ᵐ b ∂ν, IsConj y b) :
    ∃ c : ℝ≥0, ρ = (c : ℝ≥0∞) • μ.prod ν ∧ (c ≠ 0 ↔ ρ ≠ 0) := by
  have ho := hc (x,y) ρ hρ
  refine ho.1 hr _ ?_ (h.prod k) ?_
  · rw [Ne,← Measure.measure_univ_eq_zero,← Set.univ_prod_univ,Measure.prod_prod]
    exact mul_ne_zero (Measure.measure_univ_eq_zero.not.mpr hm)
      (Measure.measure_univ_eq_zero.not.mpr hn)
  · apply (Measure.ae_prod_iff_ae_ae ho.2.1).mpr
    filter_upwards [ha] with a ea
    filter_upwards [hb] with b eb
    obtain ⟨g,eg⟩ := isConj_iff.mp ea
    obtain ⟨l,el⟩ := isConj_iff.mp eb
    exact isConj_iff.mpr ⟨(g,l),Prod.ext eg el⟩

end ConjugacyInvariant

namespace PlaceProjection

open scoped CategoryTheory.MonObj

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable
  GeometricTests.partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel
  GlobalKGroup.pointBorel GlobalKGroup.points_borel GlobalKGroup.points_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V S : Finset (Place F)} {i : G.Index}

local instance componentBorel (G : GlobalKGroup F) (V : Finset (Place F)) (j : G.Indices V) :
    MeasurableSpace (G.ComponentPoints V j) := borel _

local instance componentBorelSpace (G : GlobalKGroup F) (V : Finset (Place F)) (j : G.Indices V) :
    BorelSpace (G.ComponentPoints V j) := ⟨rfl⟩

def addedImage {j : G.Indices V} {x : G.ComponentPoints V j} (m : QuotientMeasure x) :
    Measure (G.Points V) := m.image.map (Sigma.mk j)

private theorem lift_conjugator (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (g : Points i V) : ∃ l : Height Z i V, ∀ t : Height Z i V,
      g⁻¹ * t.val * g = (l⁻¹ * t * l).val := by
  obtain ⟨z,hz,he⟩ := Z.heightCorrection hv (G.indices V i) g⁻¹
  let a : Height Z i V := ⟨_,he⟩
  refine ⟨a⁻¹,fun t => ?_⟩
  rw [inv_inv]
  change g⁻¹ * t.val * g = MulAut.conj (g⁻¹ * z) t.val
  rw [map_mul,MulAut.mul_apply,MulAut.conj_apply z,← Subgroup.mem_center_iff.mp hz,
    mul_inv_cancel_right,MulAut.conj_apply,inv_inv]

variable [DecidableEq (Place F)] (h : V ⊆ S)

def restrictHom : Height Z i S →* Points i V × Points i (S \ V) where
  toFun x := splitPoints h x.val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem lift_restrictHom (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (g : Points i V × Points i (S \ V)) :
    ∃ l : Height Z i S, ∀ t, g⁻¹ * restrictHom h t * g = restrictHom h (l⁻¹ * t * l) := by
  obtain ⟨l,hl⟩ := lift_conjugator (Z := Z) (fun w => h (hv w)) ((splitPoints h).symm g)
  refine ⟨l,fun t => ?_⟩
  let e : Points i S →* Points i V × Points i (S \ V) :=
    ⟨⟨splitPoints h,rfl⟩,fun _ _ => rfl⟩
  have he := congrArg e (hl t)
  rw [map_mul,map_mul,map_inv,show e ((splitPoints h).symm g) = g from
    (splitPoints h).apply_symm_apply g] at he
  exact he

theorem jointImage_proportional (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hc : ConjugacyMeasureStatement.{u}) {x : Height Z i S} {y : Height Z i V}
    {z : Points i (S \ V)} (m : QuotientMeasure x) (n : QuotientMeasure y)
    (p : QuotientMeasure z) (e : restrictHom h x = (y.val,z)) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ jointImage h m =
      (c : ℝ≥0∞) • (originalImage n).prod (addedImage p) := by
  let j := G.indices V i
  let k := G.indices (S \ V) i
  let f := (Z.domain V j).subtype
  let t := restrictHom h (Z := Z) (i := i)
  have cf : IsClosedEmbedding f := (OrbitalLift.closed_domain Z V j).isClosedEmbedding_subtypeVal
  have ct : IsClosedEmbedding t := (splitPoints h (i := i)).isClosedEmbedding.comp
    (OrbitalLift.closed_domain Z S (G.indices S i)).isClosedEmbedding_subtypeVal
  have hf : MeasurableEmbedding f := cf.measurableEmbedding
  have ht : MeasurableEmbedding t := ct.measurableEmbedding
  have := m.sigmaFinite_image hc
  have := n.sigmaFinite_image hc
  have := p.sigmaFinite_image hc
  have : SigmaFinite (m.onLevi t) := ht.sigmaFinite_map
  have : SigmaFinite (n.onLevi f) := hf.sigmaFinite_map
  have hm := m.onLevi_invariant t hc ht.measurable (lift_restrictHom h hv)
  have hn := n.onLevi_invariant f hc hf.measurable (lift_conjugator hv)
  have ho := m.onLevi_orbit t hc ht
  change t x = (y.val,z) at e
  rw [e] at ho
  obtain ⟨c,he,hc'⟩ := ConjugacyInvariant.proportional_prod hc y.val z _ hm ho hn
    (p.image_invariant hc) (n.onLevi_nonzero f hc hf.measurable) (p.image_nonzero hc)
    (n.onLevi_orbit f hc hf) (p.image_orbit hc)
  refine ⟨c,hc'.mpr (m.onLevi_nonzero t hc ht.measurable),?_⟩
  have hj : Measurable (Sigma.mk j : Points i V → G.Points V) := continuous_sigmaMk.measurable
  have hk : Measurable (Sigma.mk k : Points i (S \ V) → G.Points (S \ V)) :=
    continuous_sigmaMk.measurable
  have eq := congrArg (Measure.map (Prod.map (Sigma.mk j) (Sigma.mk k))) he
  rw [Measure.map_smul _ (hj.prodMap hk).aemeasurable,← Measure.map_prod_map _ _ hj hk,
    QuotientMeasure.onLevi,
    Measure.map_map (hj.prodMap hk) ht.measurable,QuotientMeasure.onLevi,
    Measure.map_map hj hf.measurable] at eq
  exact eq

/-- A single finite nonzero mass fixes the scale of joint restriction. -/
theorem jointImage_eq_prod (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hc : ConjugacyMeasureStatement.{u}) {x : Height Z i S} {y : Height Z i V}
    {z : Points i (S \ V)} (m : QuotientMeasure x) (n : QuotientMeasure y)
    (p : QuotientMeasure z) (e : restrictHom h x = (y.val,z))
    {U : Set (G.Points V × G.Points (S \ V))}
    (h₀ : (originalImage n).prod (addedImage p) U ≠ 0)
    (h₁ : (originalImage n).prod (addedImage p) U ≠ ∞)
    (hU : jointImage h m U = (originalImage n).prod (addedImage p) U) :
    jointImage h m = (originalImage n).prod (addedImage p) := by
  obtain ⟨c,_,he⟩ := jointImage_proportional h hv hc m n p e
  rw [he, Measure.smul_apply, smul_eq_mul] at hU
  have eq : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj h₀ h₁).mp (hU.trans (one_mul _).symm)
  rw [he,eq,one_smul]

namespace Regular

variable {A : CoefficientCase.{u,v,w,r} F} (Y : A.Enlargement S)
    (δ : A.ζ.RegularStableClass S) (k : ↥(A.Z.semisimpleFactors (S \ A.V)))

/-- For each product lift, compare just one mass against the chosen
added measure and the original lift. -/
structure Normalization where
  added : Measure (A.G.Points (S \ A.V))
  finite : SFinite added
  ratio : ℂˣ
  patch : ∀ c, Y.pairSemisimple (c,k) ∈ δ.orbits →
    ∃ (i : A.G.Index) (x : Height A.Z i S) (y : Height A.Z i A.V)
      (z : Points i (S \ A.V)) (m : QuotientMeasure x) (n : QuotientMeasure y)
      (p : QuotientMeasure z) (a : ℂˣ) (U : Set (A.G.Points A.V × A.G.Points (S \ A.V))),
      Y.D.OrbitalRatio (Y.pairSemisimple (c,k)) m a ∧
      A.D.OrbitalRatio c n (a * ratio) ∧ restrictHom Y.P.subset x = (y.val,z) ∧
      addedImage p = added ∧ (originalImage n).prod added U ≠ 0 ∧
      (originalImage n).prod added U ≠ ∞ ∧
      jointImage Y.P.subset m U = (originalImage n).prod added U

variable {Y δ k}

def Normalization.measures (D : Normalization Y δ k) (hc : ConjugacyMeasureStatement.{u}) :
    Y.RegularFibreMeasures δ k where
  added := D.added
  finite := D.finite
  ratio := D.ratio
  product c h := by
    obtain ⟨i,x,y,z,m,n,p,a,U,hs,hv,e,he,h₀,h₁,hU⟩ := D.patch c h
    refine ⟨i,x,y,m,n,a,hs,hv,?_⟩
    rw [← he] at h₀ h₁ hU ⊢
    exact jointImage_eq_prod Y.P.subset A.T.arch hc m n p e h₀ h₁ hU

end Regular

end PlaceProjection

end Langlands.Stabilization.Geometric
