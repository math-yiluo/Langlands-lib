import Langlands.Stabilization.Geometric.RegularHeightOrbits
import Langlands.Stabilization.Geometric.HeckeInterpolation

/-! Exact interpolation of regular orbital integrals by compact type tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.CompactRepresentativeWeights MeasureTheory MeasureTheory.Measure Topology Set
open scoped Classical CategoryTheory.MonObj Pointwise

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests ArchCompact OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  LeviInduction.domainMeasurable LeviInduction.domainBorel compactGroup secondGroup borelGroup
  orbitMeasurableSpace orbitBorelSpace orbitT2 orbitLC orbitSnd

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (K : ArchCompact W V)
    {f : W.Domain V → ℂ} (hs : SmoothOnDomain W V f) (hf : CompactSupportMod W V f)

/-- A measured regular lift in a prescribed component of the height domain. -/
structure RegularArgument (W : GlobalCentralTorus M) (V : Finset (Place F)) (j : M.Indices V) where
  point : W.domain V j
  regular : ∀ v : V, ((M.localGroup v.val).component (j v)).StronglyRegular (point.val v)
  measure : QuotientMeasure point

namespace RegularArgument
variable (a : RegularArgument W V j)

/-- Ordinary evaluation on an unbundled function. -/
def eval (f : W.Domain V → ℂ) : ℂ :=
  orbitalIntegral a.point a.measure.ν (fun y => f ⟨j,y⟩)

/-- Two compact translates of the test pulled back along the orbit. -/
def pull (f : W.Domain V → ℂ) (p : K.Pair j) (q : OrbitSpace a.point) : ℂ :=
  f ⟨j,p.1.val⁻¹ * twistedOrbitFunction (MonoidHom.id _) a.point id q * p.2.val⟩

include hV hs in
theorem continuous_pull : Continuous (Function.uncurry (a.pull K f)) := by
  have hc : Continuous (fun y => f ⟨j,y⟩) := continuous_iff_continuousAt.mpr (hs.continuousAt j)
  exact hc.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv.mul
    ((height_closedEmbedding hV a.regular).continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))

include hV hf in
theorem uniform_support : ∃ D : Set (OrbitSpace a.point), IsCompact D ∧
    ∀ p q, q ∉ D → a.pull K f p q = 0 := by
  obtain ⟨C,hC,sub⟩ := hf
  let Cj := Sigma.mk (β := fun k => ↥(W.domain V k)) j ⁻¹' C
  have hj : IsCompact Cj := IsClosedEmbedding.sigmaMk.isCompact_preimage hC
  let D := ((K.group j : Set (W.domain V j)) * Cj) * (K.group j : Set (W.domain V j))
  have hd : IsCompact D := ((K.compact j).mul hj).mul (K.compact j)
  have hd' : IsCompact (Sigma.mk (β := fun k => ↥(W.domain V k)) j '' D) :=
    hd.image continuous_sigmaMk
  obtain ⟨B,hB,hb⟩ := height_bound a.regular hd'
  have he := (closed_domain W V j).isClosedEmbedding_subtypeVal.comp
    (height_closedEmbedding hV a.regular)
  refine ⟨_,he.isCompact_preimage hB,?_⟩
  intro p q hn
  by_contra hm
  apply hn
  clear hn
  induction q using Quotient.inductionOn with
  | h g =>
    let y := g⁻¹ * a.point * g
    have hy : f ⟨j,p.1.val⁻¹ * y * p.2.val⟩ ≠ 0 := hm
    obtain ⟨⟨k,t⟩,ht,z,e⟩ := sub ⟨j,p.1.val⁻¹ * y * p.2.val⟩ (subset_closure hy)
    obtain rfl : j = k := congrArg Sigma.fst e
    let d := p.1.val * t * p.2.val⁻¹
    have hdm : d ∈ D := ⟨_,⟨_,p.1.property,_,ht,rfl⟩,_,(K.group j).inv_mem p.2.property,rfl⟩
    refine hb g d ⟨d,hdm,rfl⟩ z ?_
    have heq : p.1.val.val⁻¹ * y.val * p.2.val.val = W.embedAt V j z * t.val :=
      (Sigma.mk.inj e).2.eq
    have hc : p.1.val.val * W.embedAt V j z = W.embedAt V j z * p.1.val.val :=
      mul_inv_eq_iff_eq_mul.mp (W.conj_embedAt j p.1.val.val z)
    change y.val = W.embedAt V j z * (p.1.val.val * t.val * p.2.val.val⁻¹)
    rw [← mul_assoc,← mul_assoc,← hc,mul_assoc _ _ t.val,← heq]
    group

def moment (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hs : SmoothOnDomain W V f) (hf : CompactSupportMod W V f) : C(K.Pair j, ℂ) where
  toFun p := ∫ q, a.pull K f p q ∂a.measure.ν
  continuous_toFun := by
    obtain ⟨D,hD,h⟩ := a.uniform_support hV K hf
    have : IsFiniteMeasureOnCompacts a.measure.ν := a.measure.regular.toIsFiniteMeasureOnCompacts
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support hD (a.continuous_pull hV K hs).continuousOn
      (fun p q _ => h p q)

theorem moment_one : a.moment K hV hs hf 1 = a.eval f := by
  change (∫ q, a.pull K f 1 q ∂a.measure.ν) = _
  unfold eval orbitalIntegral twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    change f ⟨j,(1 : W.domain V j)⁻¹ * (g⁻¹ * a.point * g) * 1⟩ = f ⟨j,g⁻¹ * a.point * g⟩
    rw [inv_one,one_mul,mul_one]

theorem eval_average (b : ∀ j, C(K.Pair j, ℂ)) :
    a.eval (K.average b f) = ∫ p : K.Pair j, b j p * a.moment K hV hs hf p ∂haar := by
  have : IsFiniteMeasureOnCompacts a.measure.ν := a.measure.regular.toIsFiniteMeasureOnCompacts
  let F' (p : K.Pair j) (q : OrbitSpace a.point) := b j p * a.pull K f p q
  have hc : Continuous (Function.uncurry F') :=
    ((b j).continuous.comp continuous_fst).mul (a.continuous_pull hV K hs)
  obtain ⟨D,hD,h⟩ := a.uniform_support hV K hf
  have hk : HasCompactSupport (Function.uncurry F') := by
    have hC : IsCompact (univ ×ˢ D : Set (K.Pair j × OrbitSpace a.point)) := isCompact_univ.prod hD
    refine hC.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hC.isClosed)
    rintro ⟨p,q⟩ hq
    refine ⟨mem_univ _,?_⟩
    by_contra hn
    exact hq (show F' p q = 0 by simp only [F',h p q hn,mul_zero])
  have hi : Integrable (Function.uncurry F') (haar.prod a.measure.ν) := hc.integrable_of_hasCompactSupport hk
  refine Eq.trans ?_ ((integral_integral_swap (f := F') hi).symm.trans ?_)
  · unfold eval orbitalIntegral twistedOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with q
    exact Quotient.inductionOn q fun _ => rfl
  · apply integral_congr_ae
    filter_upwards with p
    exact integral_const_mul _ _

end RegularArgument

namespace GeometricTests.ArchCompact
variable {ζ : W.Character} (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j)

include hs hf in
theorem interpolate_orbits
    (hc : ∀ j (x : W.domain V j) z,
      f ⟨j,(⟨W.embedAt V j z,hz j z⟩ : W.domain V j) * x⟩ = (ζ.onPlaces V z : ℂ)⁻¹ * f ⟨j,x⟩)
    (s : ∀ j, Finset (RegularArgument W V j)) :
    ∃ g : (hecke ζ V hV hz K).space, ∀ j, ∀ a ∈ s j, a.eval g.val = a.eval f := by
  choose b hb he using fun j => interpolate_one (haar : Measure (K.Pair j))
    (fun a : ↥(s j) => a.val.moment K hV hs hf)
  refine ⟨⟨K.average b f,K.average_mem b hV hz hb hc hs hf⟩,?_⟩
  intro j a ha
  exact (a.eval_average hV K hs hf b).trans ((he j ⟨a,ha⟩).trans (a.moment_one hV K hs hf))

include hs hf in
theorem interpolate_family
    (hc : ∀ j (x : W.domain V j) z,
      f ⟨j,(⟨W.embedAt V j z,hz j z⟩ : W.domain V j) * x⟩ = (ζ.onPlaces V z : ℂ)⁻¹ * f ⟨j,x⟩)
    {I : Type*} [Finite I] (c : I → M.Indices V) (a : ∀ i, RegularArgument W V (c i)) :
    ∃ g : (hecke ζ V hV hz K).space, ∀ i, (a i).eval g.val = (a i).eval f := by
  let S : Set (Σ j, RegularArgument W V j) := Set.range fun i => ⟨c i,a i⟩
  have hs' : S.Finite := Set.finite_range _
  have hu (j) : (Sigma.mk (β := RegularArgument W V) j ⁻¹' S).Finite :=
    hs'.preimage sigma_mk_injective.injOn
  obtain ⟨g,hg⟩ := K.interpolate_orbits hV hs hf hz hc (fun j => (hu j).toFinset)
  exact ⟨g,fun i => hg _ _ ((hu _).mem_toFinset.mpr ⟨i,rfl⟩)⟩

end GeometricTests.ArchCompact
end Langlands.Stabilization.Geometric
