import Langlands.Stabilization.Geometric.RegularOrbitSupport
import Langlands.Stabilization.Geometric.UnipotentHeckeEvaluation
import Langlands.Stabilization.Geometric.LeviOrbitMeasure

/-! Regular orbital integrals on the entire Hecke space of the height domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.QuotientIntegration Langlands.Global.AdelicGroupPoints
open Langlands.AlgebraicGeometry.PointTopology
open MeasureTheory Topology
open scoped Classical CategoryTheory.MonObj Pointwise

universe u
namespace Langlands.Stabilization.Geometric.OrbitalLift
open GeometricTests Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitT2 orbitLC orbitSnd

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V} {x : W.domain V j}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hx : ∀ v : V, ((M.localGroup v.val).component (j v)).StronglyRegular (x.val v))

include hV hx in
theorem height_closedEmbedding : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id _) x id) := by
  let r (v : V) := twistedOrbitFunction (MonoidHom.id _) (x.val v) id
  have hr (v : V) : IsClosedEmbedding (r v) := regular_closedEmbedding M (hx v)
  have e : (Subtype.val : W.domain V j → M.ComponentPoints V j) ∘
      twistedOrbitFunction (MonoidHom.id _) x id = Pi.map r ∘ (orbitProduct hV x) := by
    funext a
    exact Quotient.inductionOn a fun _ => rfl
  apply (closed_domain W V j).isClosedEmbedding_subtypeVal.of_comp_iff.mp
  have h := (IsClosedEmbedding.piMap hr).comp (orbitProduct hV x).isClosedEmbedding
  rw [← e] at h
  exact h

private theorem local_bound (M : GlobalKGroup F) {v : Place F} {a : (M.localGroup v).Index}
    {b : ((M.localGroup v).component a).points} (h : ((M.localGroup v).component a).StronglyRegular b)
    {K : Set ((M.localGroup v).component a).points} (hK : IsCompact K) :
    ∃ B : Set ((M.localGroup v).component a).points, IsCompact B ∧
      ∀ z, (∀ g, Commute z g) → ∀ y ∈ K, IsConj b (z * y) → z ∈ B := by
  cases v with
  | inl w =>
    let : NontriviallyNormedField (AtPlace F (.inl w)) := infiniteCompletionNontriviallyNormedField w
    obtain ⟨_,_⟩ := exists_normedSpace_real_infiniteCompletion w
    have : ProperSpace (AtPlace F (.inl w)) := FiniteDimensional.proper_real w.Completion
    exact h.bounded_translates hK
  | inr w =>
    let : NontriviallyNormedField (AtPlace F (.inr w)) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F w) (WithZero (Multiplicative ℤ))
    have : ProperSpace (AtPlace F (.inr w)) :=
      ProperSpace.of_locallyCompactSpace (AtPlace F (.inr w))
    exact h.bounded_translates hK

include hx in
theorem height_bound {C : Set (W.Domain V)} (hC : IsCompact C) :
    ∃ B : Set (M.ComponentPoints V j), IsCompact B ∧
      ∀ g : W.domain V j, ∀ y : W.domain V j, (⟨j,y⟩ : W.Domain V) ∈ C → ∀ z : W.Points V,
        (g⁻¹ * x * g).val = W.embedAt V j z * y.val → (g⁻¹ * x * g).val ∈ B := by
  let D := Sigma.mk (β := fun k => ↥(W.domain V k)) j ⁻¹' C
  have hc : IsCompact D := IsClosedEmbedding.sigmaMk.isCompact_preimage hC
  let p (v : V) (a : W.domain V j) := a.val v
  have hk (v : V) : IsCompact (p v '' D) :=
    hc.image ((continuous_apply v).comp continuous_subtype_val)
  choose B hB hb using fun v => local_bound M (hx v) (hk v)
  refine ⟨_,isCompact_univ_pi (fun v => (hB v).mul (hk v)),?_⟩
  intro g y hy z e v _
  have he : (g.val v)⁻¹ * x.val v * g.val v = W.embedAt V j z v * y.val v := congrFun e v
  have hz (a) : Commute (W.embedAt V j z v) a :=
    commute_of_mem_center ((W.localTorus v.val).central (j v) _ (z v)) a
  have hm : y.val v ∈ p v '' D := ⟨y,hy,rfl⟩
  have hi : IsConj (x.val v) (W.embedAt V j z v * y.val v) :=
    isConj_iff.mpr ⟨(g.val v)⁻¹,by rw [inv_inv]; exact he⟩
  exact ⟨_,hb v _ hz _ hm hi,_,hm,he.symm⟩

include hV hx in
theorem height_compact {f : W.Domain V → ℂ} (hf : CompactSupportMod W V f) :
    HasCompactSupport (twistedOrbitFunction (MonoidHom.id _) x (fun y => f ⟨j,y⟩)) := by
  obtain ⟨C,hC,sub⟩ := hf
  obtain ⟨B,hB,hb⟩ := height_bound hx hC
  have he := (closed_domain W V j).isClosedEmbedding_subtypeVal.comp (height_closedEmbedding hV hx)
  refine (he.isCompact_preimage hB).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (hB.isClosed.preimage he.continuous))
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    change f ⟨j,g⁻¹ * x * g⟩ ≠ 0 → (g⁻¹ * x * g).val ∈ B
    intro hn
    obtain ⟨⟨k,y⟩,hy,z,e⟩ := sub ⟨j,g⁻¹ * x * g⟩ (subset_closure hn)
    obtain rfl : j = k := congrArg Sigma.fst e
    exact hb g y hy z (Sigma.mk.inj e).2.eq

include hV hx in
theorem height_integrable (m : QuotientMeasure x) {f : W.Domain V → ℂ}
    (hs : SmoothOnDomain W V f) (hf : CompactSupportMod W V f) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) x (fun y => f ⟨j,y⟩)) m.ν := by
  have e : twistedOrbitFunction (MonoidHom.id _) x (fun y => f ⟨j,y⟩) =
      (fun y => f ⟨j,y⟩) ∘ twistedOrbitFunction (MonoidHom.id _) x id := by
    funext a
    exact Quotient.inductionOn a fun _ => rfl
  have hc : Continuous (fun y => f ⟨j,y⟩) := continuous_iff_continuousAt.mpr (hs.continuousAt j)
  have : IsFiniteMeasureOnCompacts m.ν := m.regular.toIsFiniteMeasureOnCompacts
  have h := height_compact hV hx hf
  rw [e] at h ⊢
  exact (hc.comp (height_closedEmbedding hV hx).continuous).integrable_of_hasCompactSupport h

variable (ζ : W.Character) (hZ : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)

/-- The ordinary integral on a regular lift, defined directly on all the
Hecke tests in the central height domain. -/
def heckeIntegral (hx : ∀ v : V, ((M.localGroup v.val).component (j v)).StronglyRegular (x.val v))
    (m : QuotientMeasure x) : (hecke ζ V hV hZ K).space →ₗ[ℂ] ℂ where
  toFun f := value m f
  map_add' f g := by
    let r (q : OrbitSpace x) := (⟨j,twistedOrbitFunction (MonoidHom.id _) x id q⟩ : W.Domain V)
    have e (a : W.Domain V → ℂ) : twistedOrbitFunction (MonoidHom.id _) x (fun y => a ⟨j,y⟩) = a ∘ r := by
      funext b
      exact Quotient.inductionOn b fun _ => rfl
    have hf := height_integrable hV hx m f.property.2.1 f.property.2.2.1
    have hg := height_integrable hV hx m g.property.2.1 g.property.2.2.1
    unfold value orbitalIntegral twistedOrbitalIntegral
    simp only [e] at hf hg ⊢
    exact integral_add hf hg
  map_smul' c f := by
    unfold value orbitalIntegral twistedOrbitalIntegral
    have e : twistedOrbitFunction (MonoidHom.id _) x (fun y => (c • f).val ⟨j,y⟩) =
        c • twistedOrbitFunction (MonoidHom.id _) x (fun y => f.val ⟨j,y⟩) := by
      funext b
      exact Quotient.inductionOn b fun _ => rfl
    rw [e]
    exact integral_smul c _

theorem heckeIntegral_apply (m : QuotientMeasure x) (f : (hecke ζ V hV hZ K).space) :
    heckeIntegral hV ζ hZ K hx m f = value m f := rfl

theorem heckeIntegral_support (m : QuotientMeasure x) (f : (hecke ζ V hV hZ K).space)
    (hd : Disjoint ((hecke ζ V hV hZ K).support f) (W.orbit (W.domain V) j x.val)) :
    heckeIntegral hV ζ hZ K hx m f = 0 := by
  rw [heckeIntegral_apply]
  unfold value orbitalIntegral twistedOrbitalIntegral
  apply integral_eq_zero_of_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g =>
    change f.val ⟨j,g⁻¹ * x * g⟩ = 0
    by_contra hn
    apply Set.disjoint_left.mp hd ⟨⟨j,g⁻¹ * x * g⟩,subset_closure hn,rfl⟩
    refine ⟨1,g⁻¹,?_⟩
    simp only [forgetHeight,map_one,one_mul,MulAut.conj_apply,Subgroup.coe_inv,inv_inv,
      Subgroup.coe_mul]

theorem heckeIntegral_supported (m : QuotientMeasure x) (s : ζ.SS V)
    (hs : W.HasSemisimpleClass (W.domain V) (W.orbit (W.domain V) j x.val) s.val) :
    (hecke ζ V hV hZ K).SupportedOver (heckeIntegral hV ζ hZ K hx m) s := by
  refine ⟨{W.orbit (W.domain V) j x.val},Set.finite_singleton _,?_,?_⟩
  · rintro _ rfl
    exact hs
  · rw [Set.sUnion_singleton]
    exact heckeIntegral_support hV hx ζ hZ K m

end Langlands.Stabilization.Geometric.OrbitalLift
