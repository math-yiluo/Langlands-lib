import Langlands.Stabilization.Local.PadicDensity
import Langlands.Stabilization.Local.PadicKeyProof
import Langlands.Endoscopy.GeometricTransfer.CentralCompatibility

/-! # From the dense kernel implication to locally constant multipliers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.PadicKey
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted Epsilon
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : SourceSpace F} {Y : StableSpace F}

private theorem fibre (Y : StableSpace F) {x y : rationalPoints Y.J}
    (h : Y.E.project x = Y.E.project y) : ∃ c, Y.E.includeCenter c * x = y := by
  have hk : y * x⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  rw [Y.S.action.kernel] at hk
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, by rw [hc, inv_mul_cancel_right]⟩

theorem downstairs_open (A : LocalMatching M Y) : IsOpenMap (downstairs A) := by
  intro U hu
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hv
  refine isOpen_induced_iff.mpr ⟨Y.E.project '' W, Y.S.action.openMap W hw, ?_⟩
  ext d
  constructor
  · rintro ⟨x, hx, hxd⟩
    obtain ⟨p, hp⟩ := d.property
    change Y.E.project p.val.val = d.val at hp
    change Y.E.project x = d.val at hxd
    obtain ⟨c, hc⟩ := fibre Y (hp.trans hxd.symm)
    let j := CentralTranslation.regular Y.φ (CentralTranslation.kernelPoint Y c) p.val
    have hj : j.val = x := hc
    have hr : j ∈ A.N.rows Y.E := by
      change A.N.Strong (Y.E.project j.val)
      rw [hj, hxd, ← hp]
      exact p.property
    refine ⟨⟨j, hr⟩, ?_, Subtype.ext ((congrArg Y.E.project hj).trans hxd)⟩
    change j.val ∈ W
    rwa [hj]
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.val.val, hp, rfl⟩

variable [CharZero F] {t : LocalTriplet G} {L : SourceLevi G M} (C : ComparisonInputs t L)
  {Z : Type w} [TopologicalSpace Z] (q : G.tests.Index → Z) (X : Set Z)
  (laws : DescentLaws.{0})

private theorem has_matches (e : LocalWeightedDatum M (WeilAt F)) : e.pair.rows.ExistsMatches := by
  intro f
  obtain ⟨g, hg⟩ := e.Y.tests.kernel.mkQ_surjective (e.transfer (M.tests.classOf f))
  refine ⟨g, fun p => ?_⟩
  exact (congrArg (e.Y.tests.eval p.val) hg).trans (e.matchesTests f p)

private theorem epsilon_near (e : LocalWeightedDatum M (WeilAt F))
    (p : e.pair.N.rows e.Y.E) (x : (sourceChart M).almost.Q)
    (h : almostAuxiliaryValue e.pair p x ≠ 0) (laws : DescentLaws.{0}) :
    ∀ᶠ r in 𝓝 p, almostAuxiliaryValue e.pair r x ≠ 0 := by
  obtain ⟨a, ha⟩ := (almostAuxiliaryRestriction e.pair p).2.1
  let z : M.tests.Q := (sourceChart M).component a x
  have hn : auxiliaryValue e.pair p z ≠ 0 := by
    rw [show auxiliaryValue e.pair p z = _ from ha a x]
    simpa [HeightChart.point] using h
  filter_upwards [(auxiliary_local e.pair laws (has_matches e) z).eventually_eq p] with r he
  obtain ⟨b, hb⟩ := (almostAuxiliaryRestriction e.pair r).2.1
  intro hr
  apply hn
  exact he.symm.trans ((hb a x).trans (by rw [hr, mul_zero]))

theorem rowTopology : RowTopology.{w} := by
  intro F _ _ _ _ _ G M t L C Z _ q X laws e
  refine ⟨downstairs_open _, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩
  intro p hp
  change ¬ LinearMap.ker (constantRow q X laws L e.pair p) ≤
    LinearMap.ker (epsilonRow C q X e.pair p) at hp
  obtain ⟨f, hf, hn⟩ := Set.not_subset.mp hp
  let x := epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
    C.invariant.integral (C.E.integral C.stable) f
  filter_upwards [epsilon_near e p x hn laws,
    (auxiliary_local e.pair laws (has_matches e) (L.constant laws f.val)).eventually_eq p]
      with r hr he
  intro hk
  exact hr (hk (show f ∈ LinearMap.ker (constantRow q X laws L e.pair r) from he.trans hf))

private def Represents {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D N : V →ₗ[ℂ] ℂ) (a : ℂ) : Prop := (∀ f, N f = a * D f) ∧ (D = 0 → a = 0)

private theorem factor_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D N : V →ₗ[ℂ] ℂ} {a b : ℂ} (ha : Represents D N a) (hb : Represents D N b) : a = b := by
  by_cases hd : D = 0
  · exact (ha.2 hd).trans (hb.2 hd).symm
  obtain ⟨f, hf⟩ := Function.ne_iff.mp (show (fun f => D f) ≠ fun _ => 0 from
    fun he => hd (LinearMap.ext (congrFun he)))
  exact mul_right_cancel₀ hf ((ha.1 f).symm.trans (hb.1 f))

private theorem factor_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D N : V →ₗ[ℂ] ℂ) (h : LinearMap.ker D ≤ LinearMap.ker N) : ∃ a, Represents D N a := by
  by_cases hd : D = 0
  · refine ⟨0, fun f => ?_, fun _ => rfl⟩
    rw [zero_mul]
    exact h (show f ∈ LinearMap.ker D by simp [hd])
  obtain ⟨g, hg⟩ := Function.ne_iff.mp (show (fun f => D f) ≠ fun _ => 0 from
    fun he => hd (LinearMap.ext (congrFun he)))
  change D g ≠ 0 at hg
  refine ⟨N g / D g, fun f => ?_, fun e => (hd e).elim⟩
  have he : N (D g • f - D f • g) = 0 := h (by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self])
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at he
  rw [div_mul_eq_mul_div, eq_div_iff hg, mul_comm, he, mul_comm]

private theorem related (A : LocalMatching M Y) (p r : A.N.rows Y.E)
    (c : rationalPoints Y.E.C.toGrp)
    (hc : geometricConjugate Y.φ (Y.E.includeCenter c * p.val.val) r.val.val)
    {a b : ℂ}
    (hp : Represents (constantRow q X laws L A p) (epsilonRow C q X A p) a)
    (hr : Represents (constantRow q X laws L A r) (epsilonRow C q X A r) b) : a = b := by
  refine factor_unique hp ⟨fun f => ?_, fun hd => hr.2 ?_⟩
  · exact ((covariance C q X laws f b A p).1 r c hc).mp (hr.1 f)
  apply LinearMap.ext
  intro f
  have hz : auxiliaryValue A p (L.constant laws f.val) = 0 :=
    congrArg (fun D : tests00 G.tests q X →ₗ[ℂ] ℂ => D f) hd
  change auxiliaryValue A r (L.constant laws f.val) = 0
  rw [(auxiliaryCovariance A p).2.1 r c hc, LinearMap.smul_apply, hz, smul_zero]

private theorem scalar_local (e : LocalWeightedDatum M (WeilAt F))
    (a : e.pair.N.rows e.Y.E → ℂ)
    (ha : ∀ p, Represents (constantRow q X laws L e.pair p) (epsilonRow C q X e.pair p) (a p))
    (h : ∀ p, constantRow q X laws L e.pair p ≠ 0 ∨
      ∀ᶠ r in 𝓝 p, epsilonRow C q X e.pair r = 0) : IsLocallyConstant a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  rcases h p with hd | hz
  · obtain ⟨f, hf⟩ : ∃ f, constantRow q X laws L e.pair p f ≠ 0 := by
      by_contra! h0
      exact hd (LinearMap.ext h0)
    let x := epsilon (EpsilonSchwartz.leviChart (sourceChart M)) G.tests q X L.L.regular
      C.invariant.integral (C.E.integral C.stable) f
    let y := L.constant laws f.val
    let S := {r : e.pair.N.rows e.Y.E | auxiliaryValue e.pair r y ≠ 0}
    have hopen : IsOpen S := (auxiliary_local e.pair laws (has_matches e) y) {0}ᶜ
    have hl := almostAuxiliaryRecovery e.pair laws (has_matches e) L f.val x a
      (fun r => (ha r).1 f)
    have hn := (eventually_nhds_subtype_iff S ⟨p, hf⟩ (fun r => a r = a p)).mp
      (hl.eventually_eq ⟨p, hf⟩)
    change ∀ᶠ r in 𝓝[S] p, a r = a p at hn
    rwa [hopen.nhdsWithin_eq hf] at hn
  have hu (r) (hr : epsilonRow C q X e.pair r = 0) : a r = 0 := by
    refine factor_unique (ha r) ⟨fun f => ?_, fun _ => rfl⟩
    rw [hr, LinearMap.zero_apply, zero_mul]
  exact hz.mono fun r hr => (hu r hr).trans (hu p hz.self_of_nhds).symm

omit [CharZero F] in
private theorem onto (A : LocalMatching M Y) : Function.Surjective (downstairs A) := by
  intro d
  obtain ⟨p, hp⟩ := d.property
  exact ⟨p, Subtype.ext hp⟩

private theorem descend_scalar (e : LocalWeightedDatum M (WeilAt F))
    (a : e.pair.N.rows e.Y.E → ℂ)
    (ha : ∀ p, Represents (constantRow q X laws L e.pair p) (epsilonRow C q X e.pair p) (a p))
    (hl : IsLocallyConstant a) :
    ∃ b : baseRows e.pair → ℂ, IsLocallyConstant b ∧ ∀ p, b (downstairs e.pair p) = a p := by
  let π := downstairs e.pair
  let j := Function.surjInv (onto e.pair)
  have hj : Function.RightInverse j π := Function.rightInverse_surjInv (onto e.pair)
  have he (p) : a (j (π p)) = a p := by
    obtain ⟨c, hc⟩ := fibre e.Y (x := (j (π p)).val.val) (y := p.val.val)
      (congrArg Subtype.val (hj (π p)))
    apply related C q X laws e.pair _ _ c _ (ha _) (ha _)
    rw [hc]
    exact ⟨1, TwistedSpace.conj_one _ _⟩
  refine ⟨a ∘ j, ?_, he⟩
  intro S
  have hset : (a ∘ j) ⁻¹' S = π '' (a ⁻¹' S) := by
    ext d
    constructor
    · exact fun hd => ⟨j d, hd, hj d⟩
    · rintro ⟨p, hp, rfl⟩
      change a (j (π p)) ∈ S
      rwa [he]
  rw [hset]
  exact downstairs_open e.pair _ (hl S)

set_option maxHeartbeats 1000000 in
theorem denseCriterion : DenseCriterion.{w} := by
  intro F _ _ _ _ _ G M t L C Z _ q X laws h
  have dense (hk : KeyOne C q X laws) : ∀ e, Dense (kernelLocus C q X laws (C.E.levi e).pair) := by
    obtain ⟨s, hs⟩ := hk
    intro e p
    apply subset_closure
    intro f hf
    have he : auxiliaryValue (C.E.levi e).pair p (L.constant laws f.val) = 0 := hf
    exact (hs.2 e p f).trans (by rw [he, mul_zero])
  have recover (hd : ∀ e, Dense (kernelLocus C q X laws (C.E.levi e).pair)) :
      ∃ s : Factors C, Multiplies C q X laws s ∧ Normalized C q X laws s := by
    have ex (e) : ∃ s : baseRows (C.E.levi e).pair → ℂ, IsLocallyConstant s ∧
        ∀ p, Represents (constantRow q X laws L (C.E.levi e).pair p)
          (epsilonRow C q X (C.E.levi e).pair p) (s (downstairs (C.E.levi e).pair p)) := by
      let A := (C.E.levi e).pair
      have hk (p : A.N.rows (C.E.levi e).Y.E) : p ∈ kernelLocus C q X laws A :=
        (rowTopology C q X laws (C.E.levi e)).2.closure_subset (hd e p)
      choose a ha using fun p => factor_exists (constantRow q X laws L A p)
        (epsilonRow C q X A p) (hk p)
      obtain ⟨b, hb, he⟩ := descend_scalar C q X laws (C.E.levi e) a ha
        (scalar_local C q X laws _ a ha (h e))
      exact ⟨b, hb, fun p => (he p).symm ▸ ha p⟩
    choose s hs hrep using ex
    exact ⟨s, ⟨hs, fun e p => (hrep e p).1⟩, fun e p => (hrep e p).2⟩
  refine ⟨⟨dense, fun hd => (recover hd).imp fun _ hr => hr.1⟩, ?_, ?_⟩
  · intro hk
    obtain ⟨s, hs, ns⟩ := recover (dense hk)
    refine ⟨s, ⟨hs, ns⟩, ?_⟩
    rintro b ⟨hb, nb⟩
    funext e d
    obtain ⟨p, rfl⟩ := onto (C.E.levi e).pair d
    exact factor_unique (D := constantRow q X laws L (C.E.levi e).pair p)
      (N := epsilonRow C q X (C.E.levi e).pair p)
      ⟨hb.2 e p, nb e p⟩ ⟨hs.2 e p, ns e p⟩
  intro s hs ns e p r c hc
  exact related C q X laws (C.E.levi e).pair p r c hc ⟨hs.2 e p, ns e p⟩ ⟨hs.2 e r, ns e r⟩

theorem padicDensity : DensityStatement.{w} := ⟨rowTopology, denseCriterion⟩

end Langlands.Stabilization.Local.PadicKey
