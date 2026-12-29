import Langlands.Stabilization.Geometric.RegularHaarNormalization

/-! Translated coherent lifts and the full regular normalization. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift DistributionBasis Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

namespace OrbitalLift
variable {H : Type*} [Group H] [TopologicalSpace H]

private theorem transport_same {C D : Subgroup H} (he : D = C)
    (v : @Measure (LeftQuotient C) (borel _)) (hn : v ≠ 0)
    (hr : letI := borel (LeftQuotient C); v.Regular)
    (hi : letI := borel (LeftQuotient C)
          ∀ g : H, MeasurePreserving (Langlands.Induction.quotientRight C g) v v) :
    letI := borel (LeftQuotient C)
    letI := borel (LeftQuotient D)
    ∃ w : Measure (LeftQuotient D), HEq w v ∧ w ≠ 0 ∧ w.Regular ∧
      (∀ g : H, MeasurePreserving (Langlands.Induction.quotientRight D g) w w) ∧
      ∀ (f : LeftQuotient C → ℂ) (g : LeftQuotient D → ℂ),
        (∀ b : H, g (Quotient.mk _ b) = f (Quotient.mk _ b)) →
          (∫ t, g t ∂w) = ∫ t, f t ∂v := by
  subst D
  let _ := borel (LeftQuotient C)
  refine ⟨v,HEq.rfl,hn,hr,hi,fun f g h => ?_⟩
  rw [show g = f from funext fun t => Quotient.inductionOn t h]

theorem translated_measure {x : H} (m : QuotientMeasure x) (k : H) (hk : ∀ g, Commute k g) :
    ∃ n : QuotientMeasure (k * x), HEq n.ν m.ν ∧ ∀ f : H → ℂ,
      orbitalIntegral (k * x) n.ν f = integral m k hk f := by
  obtain ⟨v,he,hn,hr,hi,ht⟩ := transport_same (centralizer_mul x k hk) m.ν m.nonzero
    m.regular m.invariant
  refine ⟨⟨v,hn,hr,hi⟩,he,fun f => ?_⟩
  exact ht (fun q => f (conjugate x k hk q)) (twistedOrbitFunction (MonoidHom.id H) (k*x) f)
    (fun _ => rfl)

end OrbitalLift

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} {δ : ζ.RegularStableClass V}
    {P : HaarFamily W V}

namespace HaarFamily

/-- The assigned centralizer measure stays fixed under translation by any
central element of the ambient group of a component. -/
def CentralImages (P : HaarFamily W V) : Prop :=
  ∀ (i : V) (j : (M.localGroup i.val).Index) (k : ((M.localGroup i.val).component j).points),
    (∀ g, Commute k g) → ∀ x, P.image i j (k * x) = P.image i j x

theorem CentralImages.translate (hp : P.CentralImages) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {j : M.Indices V} {x : W.domain V j} {m : QuotientMeasure x} (hm : P.At m)
    (k : W.domain V j) (hk : ∀ g, Commute k g)
    {n : QuotientMeasure (k*x)} (he : HEq n.ν m.ν) : P.At n := by
  have hc (g : M.ComponentPoints V j) : Commute k.val g := by
    obtain ⟨z,hz,hgz⟩ := W.heightCorrection hV j g
    have e : k.val * (g*z) = (g*z) * k.val := congrArg Subtype.val (hk ⟨g*z,hgz⟩).eq
    rw [mul_assoc g z,← Subgroup.mem_center_iff.mp hz k.val,← mul_assoc,← mul_assoc] at e
    exact mul_right_cancel e
  have hl (i : V) (a : ((M.localGroup i.val).component (j i)).points) : Commute (k.val i) a := by
    have e := congrFun (hc (Pi.mulSingle i a)).eq i
    simp only [Pi.mul_apply,Pi.mulSingle_eq_same] at e
    exact e
  have eq (i : V) : P.image i (j i) ((k*x).val i) = P.image i (j i) (x.val i) :=
    hp i (j i) (k.val i) (hl i) (x.val i)
  unfold At
  rw [funext eq]
  exact NormalizedAt.central hm k hc he

end HaarFamily

namespace DistributionBasis

variable (ho : ∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), B.HasOrbitalIntegral c.val)

include ho in
theorem regularKernelAt_singleton (L : RegularLifts δ) (hs : Subsingleton ↥δ.orbits) :
    B.RegularKernelAt L := by
  obtain ⟨a,ha⟩ := δ.nonempty
  let c : ↥δ.orbits := ⟨a,ha⟩
  have hx : (⟨L.component c,(L.point c).val⟩ : M.Points V) ∈ c.val.val := by
    rw [← L.represents]
    exact W.mem_orbit _ _ _
  obtain ⟨r,hr⟩ := ((ho δ c).existsUnique (y := L.point c) hx (L.measure c)).exists
  apply (B.regularKernelAt_iff L (ho δ)).mpr
  exact ⟨r,fun b => (hs.elim c b) ▸ hr⟩

include ho in
set_option maxHeartbeats 800000 in
theorem commonRatio_of_translates (L : RegularLifts δ) (hm : ∀ c, P.At (L.measure c))
    (h : Subsingleton ↥δ.orbits ∨ P.CentralImages ∧ P.MatchesBasis B) : B.CommonRatio L := by
  intro k hk δ' e _hg he hs
  choose n hn hv using fun c => translated_measure (L.measure c) (k c) (hk c)
  let L' : RegularLifts δ' := {
    component := fun b => L.component (e.symm b)
    point := fun b => k (e.symm b) * L.point (e.symm b)
    represents := fun b => (he (e.symm b)).trans (by rw [e.apply_symm_apply])
    stable := fun b b' => hs (e.symm b) (e.symm b')
    measure := fun b => n (e.symm b) }
  have hker : B.RegularKernelAt L' := by
    rcases h with hsing|⟨hc,hb⟩
    · exact regularKernelAt_singleton ho L' (e.symm.injective.subsingleton)
    obtain ⟨U,hu,hu'⟩ := hb δ'
    apply hu'.transfer (ho δ') hu
    exact fun b => hc.translate T.arch (hm (e.symm b)) _ (hk (e.symm b)) (hn (e.symm b))
  obtain ⟨a,ha⟩ := (B.regularKernelAt_iff L' (ho δ')).mp hker
  refine ⟨a,fun c f => ?_⟩
  rw [← hv c]
  let w (b : ↥δ.orbits) := OrbitalLift.value (n b) f
  exact (congrArg w (e.symm_apply_apply c).symm).trans ((ha (e c)).value_eq f)

include ho in
theorem normalization_of_translates (hp : P.RegularImages ζ)
    (hb : B.stablyNull = B.regularStableKernel)
    (h : (∀ δ : ζ.RegularStableClass V, Subsingleton ↥δ.orbits) ∨
      P.CentralImages ∧ P.MatchesBasis B)
    (z : ζ.RegularStableClass V → W.Points V) :
    ∃ N : B.RegularNormalization, P.OnLifts N ∧ ∀ δ, (N.lifts δ).centralOffset = z δ := by
  choose L hz hm using fun δ => HaarFamily.regularLifts T.arch hp δ (z δ)
  have hr (δ) : B.CommonRatio (L δ) :=
    commonRatio_of_translates ho (L δ) (hm δ) (h.imp_left fun hs => hs δ)
  have hx (δ : ζ.RegularStableClass V) (c : ↥δ.orbits) :
      (⟨(L δ).component c,((L δ).point c).val⟩ : M.Points V) ∈ c.val.val := by
    rw [← (L δ).represents]
    exact W.mem_orbit _ _ _
  have hi (δ : ζ.RegularStableClass V) (c : ↥δ.orbits) (f : T.space) :=
    ((ho δ c).spec (y := (L δ).point c) (hx δ c) ((L δ).measure c)).integrable f
  have hn (f : T.space) : f ∈ B.stablyNull ↔ ∀ δ, ∑ c, (L δ).value c f = 0 := by
    rw [hb,B.mem_regularStableKernel]
    apply forall_congr'
    intro δ
    obtain ⟨a,ha⟩ := CommonRatio.value _ _ (hr δ)
    simp_rw [ha]
    rw [← Finset.mul_sum,mul_eq_zero,or_iff_right (Units.ne_zero a),regularStableSum,
      LinearMap.sum_apply,← Finset.sum_attach δ.orbits]
    rfl
  exact ⟨⟨L,hi,hr,hn⟩,hm,hz⟩

end DistributionBasis
end Langlands.Stabilization.Geometric
