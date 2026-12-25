import Langlands.Endoscopy.Weighted.UnitIntegrability
import Langlands.Endoscopy.Weighted.OuterQuotientProof

/-! # Proof of the integrability of the intermediate weights at a fixed shift

`leviFiberIntegrability` proves `LeviFiberIntegrabilityStatement`: right invariance under
the open level makes the weighted integrand on `Z \ G` locally constant, and
`outerQuotient` reduces its integrability to the finitely many fibers over the outer
quotient, each a constant multiple of an unweighted Levi integrand.
`shiftedUnitIntegrability` proves `ShiftedUnitIntegrabilityStatement` by applying the
first criterion to each projected weight, with the pullback of the twisted unit to the
Levi space as Schwartz–Bruhat test. -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t e u v w s

section Single

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}

/-- A function on `G` invariant under right translation by an open subgroup is
continuous, since it is constant on the neighbourhood `gK` of each `g`. -/
theorem continuous_of_rightInvariant_openSubgroup {E : Type*} [TopologicalSpace E]
    (K : OpenSubgroup G) (φ : G → E) (hφ : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hn : {x : G | g⁻¹ * x ∈ K} ∈ 𝓝 g := by
    refine ((K.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds ?_)
    change g⁻¹ * g ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  refine (continuousAt_const : ContinuousAt (fun _ : G => φ g) g).congr
    (Filter.mem_of_superset hn fun x hx => ?_)
  change φ g = φ x
  have hx' : g * (g⁻¹ * x) = x := mul_inv_cancel_left g x
  rw [← hx', hφ g _ hx]

/-- The weighted integrand on `Z \ G` is continuous when the test is invariant
under conjugation by an open subgroup on which the character is trivial and the
weight is right invariant. -/
theorem continuous_twistedIntegrand_of_level (B : TwistedSpace G X) (p : X) (Z : Subgroup G)
    (hp : Z ≤ B.centralizer p) (ω : G →* ℂˣ) (hω : ∀ z : Z, ω z = 1) (f : X → ℂ) (v : G → ℂ)
    (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g) (K : OpenSubgroup G)
    (hωK : ∀ k ∈ K, ω k = 1) (hfK : ∀ k ∈ K, ∀ x, f (B.conj k x) = f x)
    (hvK : ∀ g, ∀ k ∈ K, v (g * k) = v g) :
    Continuous (twistedIntegrand B p Z hp ω hω f v hv) := by
  refine (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.2 ?_
  refine continuous_of_rightInvariant_openSubgroup K _ fun g k hk => ?_
  change f (B.conj (g * k) p) * (ω (g * k) : ℂ) * v (g * k) = f (B.conj g p) * (ω g : ℂ) * v g
  rw [B.conj_mul, hfK k hk, map_mul, hωK k hk, mul_one, hvK g k hk]

end Single

/-- The criterion for a single weight: the integrand is continuous, and by the finite
outer sum its integrability reduces to the Levi fibers, which are constant multiples of
the given unweighted integrands. -/
theorem leviFiberIntegrability : LeviFiberIntegrabilityStatement.{u,v,w} := by
  intro G _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ H Z A dg _ dm _ O j R L hOM X B p hp ω hω f v hv K
    hK hωK hfK hvHK hT hfib φ
  have hvK : ∀ g, ∀ k ∈ K, v (g * k) = v g := fun g k hk => by
    simpa only [OneMemClass.coe_one, one_mul] using hvHK 1 g k hk
  have hφc : Continuous φ :=
    continuous_twistedIntegrand_of_level B p Z hp ω hω f v hv K hωK hfK hvK
  have hφm : StronglyMeasurable φ := hφc.stronglyMeasurable
  refine ⟨hφm, ?_⟩
  obtain ⟨T, hTc, hT⟩ := hT
  obtain ⟨T', -, -, -, hT'⟩ := outerQuotient.{u,w} O K hK T hTc
  have hsupp : Function.support φ ⊆ leftQuotientProjection hOM.sub ⁻¹' T := by
    intro q hq
    induction q using Quotient.inductionOn with
    | h g =>
      refine hT g fun h0 => hq ?_
      change f (B.conj g p) * (ω g : ℂ) * v g = 0
      rw [h0, zero_mul, zero_mul]
  have hinv : ∀ (k : K) q, φ (rightTranslate Z k.val q) = φ q := by
    intro k q
    induction q using Quotient.inductionOn with
    | h g =>
      change f (B.conj (g * k.val) p) * (ω (g * k.val) : ℂ) * v (g * k.val) =
        f (B.conj g p) * (ω g : ℂ) * v g
      rw [B.conj_mul, hfK k.val k.property, map_mul, hωK k.val k.property, mul_one,
        hvK g k.val k.property]
  refine (hT' j R L hOM φ hφm hsupp hinv).1.2 fun g _ => ?_
  have heq : outerFiber j φ g = fun q : LeftQuotient A =>
      f (B.conj ((j q.out).val * g) p) * (ω (j q.out).val : ℂ) * ((ω g : ℂ) * v g) := by
    funext q
    change f (B.conj ((j q.out).val * g) p) * (ω ((j q.out).val * g) : ℂ) *
      v ((j q.out).val * g) = _
    have hv' : v ((j q.out).val * g) = v g := by
      simpa only [mul_one] using hvHK (j q.out) g 1 K.one_mem
    rw [hv', map_mul, Units.val_mul]
    ring
  rw [heq]
  exact (hfib g).mul_const _

section Twisted

variable {G : Type u} [Group G] {X : Type v} {B : TwistedSpace G X}

/-- Conjugation by the identity is trivial. -/
theorem twistedSpace_conj_one (B : TwistedSpace G X) (x : X) : B.conj 1 x = x := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- The twisted coset of a twisted unit is stable under conjugation by its level. -/
theorem conj_mem_twistedUnit_coset [TopologicalSpace G] (U : TwistedUnit B) {k : G}
    (hk : k ∈ U.K) {x : X} (hx : x ∈ (fun a => B.left a U.origin) '' (U.K : Set G)) :
    B.conj k x ∈ (fun a => B.left a U.origin) '' (U.K : Set G) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hbe⟩ : B.right U.origin k ∈ (fun a => B.left a U.origin) '' (U.K : Set G) := by
    rw [U.normalizes]
    exact ⟨k, hk, rfl⟩
  have hbe' : B.left b U.origin = B.right U.origin k := hbe
  refine ⟨k⁻¹ * a * b, U.K.mul_mem (U.K.mul_mem (U.K.inv_mem hk) ha) hb, ?_⟩
  change B.left (k⁻¹ * a * b) U.origin = B.right (B.left k⁻¹ (B.left a U.origin)) k
  rw [← B.mul_left, B.commute, ← hbe', ← B.mul_left]

/-- The test of a twisted unit is invariant under conjugation by its level. -/
theorem twistedUnit_test_conj [TopologicalSpace G] (U : TwistedUnit B) {k : G} (hk : k ∈ U.K)
    (x : X) : U.test B (B.conj k x) = U.test B x := by
  have hiff : B.conj k x ∈ (fun a => B.left a U.origin) '' (U.K : Set G) ↔
      x ∈ (fun a => B.left a U.origin) '' (U.K : Set G) := by
    refine ⟨fun h => ?_, conj_mem_twistedUnit_coset U hk⟩
    have h' := conj_mem_twistedUnit_coset U (U.K.inv_mem hk) h
    rwa [← B.conj_mul, mul_inv_cancel, twistedSpace_conj_one] at h'
  unfold TwistedUnit.test
  by_cases hx : x ∈ (fun a => B.left a U.origin) '' (U.K : Set G)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx (hiff.1 h)]

variable [TopologicalSpace G] [TopologicalSpace X]

/-- Conjugation by a fixed element is continuous on a topological twisted space. -/
theorem twistedSpace_continuous_conj (hB : B.IsTopological) (g : G) : Continuous (B.conj g) :=
  hB.continuous_right.comp
    ((hB.continuous_left.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

/-- Conjugation by a fixed element is a homeomorphism of a topological twisted space,
with inverse the conjugation by the inverse element. -/
theorem twistedSpace_isClosedEmbedding_conj (hB : B.IsTopological) (g : G) :
    IsClosedEmbedding (B.conj g) := by
  let e : X ≃ₜ X :=
    { toFun := B.conj g
      invFun := B.conj g⁻¹
      left_inv := fun x => by rw [← B.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
      right_inv := fun x => by rw [← B.conj_mul, inv_mul_cancel, twistedSpace_conj_one]
      continuous_toFun := twistedSpace_continuous_conj hB g
      continuous_invFun := twistedSpace_continuous_conj hB g⁻¹ }
  exact e.isClosedEmbedding

/-- Left translation by a fixed element is a homeomorphism of a topological twisted space. -/
theorem twistedSpace_isClosedEmbedding_left (hB : B.IsTopological) (g : G) :
    IsClosedEmbedding (B.left g) := by
  have hc : ∀ g : G, Continuous (B.left g) := fun g =>
    hB.continuous_left.comp (continuous_const.prodMk continuous_id)
  let e : X ≃ₜ X :=
    { toFun := B.left g
      invFun := B.left g⁻¹
      left_inv := fun x => by rw [← B.mul_left, inv_mul_cancel, B.one_left]
      right_inv := fun x => by rw [← B.mul_left, mul_inv_cancel, B.one_left]
      continuous_toFun := hc g
      continuous_invFun := hc g⁻¹ }
  exact e.isClosedEmbedding

/-- The twisted coset of a twisted unit is compact. -/
theorem isCompact_twistedUnit_coset (hB : B.IsTopological) (U : TwistedUnit B) :
    IsCompact ((fun a => B.left a U.origin) '' (U.K : Set G)) :=
  U.isCompact.image (hB.continuous_left.comp (continuous_id.prodMk continuous_const))

/-- The twisted coset of a twisted unit is open. -/
theorem isOpen_twistedUnit_coset (hB : B.IsTopological) (U : TwistedUnit B) :
    IsOpen ((fun a => B.left a U.origin) '' (U.K : Set G)) :=
  hB.open_left U.origin _ U.isOpen

/-- The indicator of a clopen set is locally constant. -/
theorem isLocallyConstant_indicator_one_of_isClopen {Y : Type*} [TopologicalSpace Y]
    {V : Set Y} (ho : IsOpen V) (hc : IsClosed V) :
    IsLocallyConstant (V.indicator fun _ => (1 : ℂ)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : x ∈ V
  · filter_upwards [ho.mem_nhds hx] with y hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
  · filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

/-- The test of a twisted unit on a Hausdorff topological twisted space is locally
constant, its coset being compact and open. -/
theorem isLocallyConstant_twistedUnit_test [T2Space X] (hB : B.IsTopological)
    (U : TwistedUnit B) : IsLocallyConstant (U.test B) :=
  isLocallyConstant_indicator_one_of_isClopen (isOpen_twistedUnit_coset hB U)
    (isCompact_twistedUnit_coset hB U).isClosed

end Twisted

section Levi

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  [TopologicalSpace X] {B : TwistedSpace G X} {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type s} [TopologicalSpace Y] {C : TwistedSpace M Y} {H : Subgroup G}

/-- A map of twisted spaces intertwining the left actions through a topological
isomorphism onto a closed subgroup is a closed embedding: in left charts it is the
inclusion of the subgroup. -/
theorem isClosedEmbedding_of_left_intertwines (hB : B.IsTopological) (hC : C.IsTopological)
    (hH : IsClosed (H : Set G)) (j : M ≃ₜ* H) (ι : Y → X)
    (hιl : ∀ m x, ι (C.left m x) = B.left (j m).val (ι x)) (y : Y) : IsClosedEmbedding ι := by
  have he : ι = (B.chartHomeomorph hB (ι y)) ∘ (Subtype.val ∘ j) ∘
      (C.chartHomeomorph hC y).symm := by
    funext x
    obtain ⟨m, rfl⟩ := (C.chartHomeomorph hC y).surjective x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact hιl m y
  rw [he]
  exact (B.chartHomeomorph hB (ι y)).isClosedEmbedding.comp
    ((hH.isClosedEmbedding_subtypeVal.comp j.toHomeomorph.isClosedEmbedding).comp
      (C.chartHomeomorph hC y).symm.isClosedEmbedding)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Conjugation commutes with a map intertwining the left and right actions. -/
theorem twistedSpace_conj_of_intertwines (j : M ≃ₜ* H) (ι : Y → X)
    (hιl : ∀ m x, ι (C.left m x) = B.left (j m).val (ι x))
    (hιr : ∀ m x, ι (C.right x m) = B.right (ι x) (j m).val) (m : M) (x : Y) :
    B.conj (j m).val (ι x) = ι (C.conj m x) := by
  have hinv : ((j m).val)⁻¹ = (j m⁻¹).val := (congrArg Subtype.val (map_inv j m)).symm
  unfold TwistedSpace.conj
  rw [hinv, ← hιl, ← hιr]

omit [TopologicalSpace M] [TopologicalSpace Y] in
/-- Conjugation commutes with left translation by a central element. -/
theorem twistedSpace_conj_left_of_mem_center {c : M} (hc : c ∈ Subgroup.center M) (m : M)
    (x : Y) : C.conj m (C.left c x) = C.left c (C.conj m x) := by
  have hc' : m⁻¹ * c = c * m⁻¹ := Subgroup.mem_center_iff.1 hc m⁻¹
  unfold TwistedSpace.conj
  rw [← C.mul_left, hc', C.mul_left, C.commute]

end Levi

/-- The intermediate integrals converge at every shift in general position near one:
the single weight criterion applies to each projected weight, with the pullback of the
twisted unit to the Levi space as Schwartz–Bruhat test. -/
theorem shiftedUnitIntegrability : ShiftedUnitIntegrabilityStatement.{t,e,v,w,s} := by
  intro F _ _ _ _ I _ S G _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ H Z A dg _ dm _ O j R L hOM X _ _ B U
    P D Y _ _ C ι y z hB hC hιl hιr hz hint hinv hev
  have hιe : IsClosedEmbedding ι :=
    isClosedEmbedding_of_left_intertwines hB hC O.closed j ι hιl y
  filter_upwards [hev] with h hh
  obtain ⟨hph, T, hT, hTsupp⟩ := hh
  intro J
  have hfib : ∀ g, Integrable (fun q : LeftQuotient A =>
      U.test B (B.conj ((j q.out).val * g) (P.p h)) * (P.ω (j q.out).val : ℂ)) L.ν := by
    intro g
    have hΨ : IsClosedEmbedding (fun x => B.conj g (ι (C.left (z h) x))) :=
      (twistedSpace_isClosedEmbedding_conj hB g).comp
        (hιe.comp (twistedSpace_isClosedEmbedding_left hC (z h)))
    let φ : SchwartzBruhat Y := ⟨fun x => U.test B (B.conj g (ι (C.left (z h) x))),
      show IsLocallyConstant _ ∧ HasCompactSupport _ from
        ⟨(isLocallyConstant_twistedUnit_test hB U).comp_continuous hΨ.continuous,
          HasCompactSupport.intro (hΨ.isCompact_preimage (isCompact_twistedUnit_coset hB U))
            fun x hx => Set.indicator_of_notMem (show B.conj g (ι (C.left (z h) x)) ∉
              (fun a => B.left a U.origin) '' (U.K : Set G) from hx) _⟩⟩
    have heq : (fun q : LeftQuotient A =>
        U.test B (B.conj ((j q.out).val * g) (P.p h)) * (P.ω (j q.out).val : ℂ)) =
        fun q => φ (C.conj q.out y) * (P.ω (j q.out).val : ℂ) := by
      funext q
      congr 1
      change _ = U.test B (B.conj g (ι (C.left (z h) (C.conj q.out y))))
      rw [hph, B.conj_mul, twistedSpace_conj_of_intertwines j ι hιl hιr,
        twistedSpace_conj_left_of_mem_center (hz h)]
    rw [heq]
    exact hint φ
  exact (leviFiberIntegrability.{t,v,w} hOM B (P.p h) (P.hp h) P.ω P.hω (U.test B)
    (fun x => twistedWeight D.Φ J.val (D.T J x)) (D.invariant J) ⟨U.K, U.isOpen⟩ U.isCompact
    D.unramified (fun k hk x => twistedUnit_test_conj U hk x) (hinv J) ⟨T, hT, hTsupp⟩ hfib).2

/-- Both criteria of `UnitIntegrabilityStatement`. -/
theorem unitIntegrability : UnitIntegrabilityStatement.{t,e,u,v,w,s} :=
  ⟨leviFiberIntegrability, shiftedUnitIntegrability⟩

end Langlands.Endoscopy.Weighted.Unramified
