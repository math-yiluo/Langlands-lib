import Langlands.Endoscopy.Generic.ExponentialFiltration
import Langlands.Endoscopy.Generic.TwistedFiltrationProof
import Langlands.Endoscopy.Generic.TwistedDualityProof
import Langlands.Endoscopy.Generic.ExponentialCoordinatesProof
import Langlands.Endoscopy.Generic.ExponentialBoundsProof
import Langlands.Endoscopy.Generic.ChartContractionProof

/-! # Twisted filtrations by restriction of exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered NormedSpace
open scoped Pointwise _root_.Topology
universe g h w o k
namespace ExponentialFiltration

private theorem chooseSeq {X : Type*} {R : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, R n x) : ∃ x : ℕ → X, ∀ᶠ n in atTop, R n (x n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose x hx using fun n => hN (max n N) (le_max_right _ _)
  refine ⟨x, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [max_eq_left hn] using hx n

variable {F : Type} [NontriviallyNormedField F]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E]

private def W (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E) (z : E) : Set E :=
  {y | ψ.complex (β (-z) y) = 1}

private theorem conductor (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E)
    (z : E) (c : Fˣ) (y : E) (hy : y ∈ W ψ β z) :
    inversePhase ψ β z c ((c : F) ^ 2 • y) = 1 := by
  rw [Units.ext_iff]
  change ψ.complex (β (-((c ^ 2)⁻¹ • z)) ((c : F) ^ 2 • y)) = 1
  rw [← smul_neg, Units.smul_def, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  exact hy

private theorem vanishing (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E)
    (z y : E) (c : Fˣ) (hy : β z y = 0) : inversePhase ψ β z c y = 1 := by
  rw [Units.ext_iff]
  change ψ.complex (β (-((c ^ 2)⁻¹ • z)) y) = 1
  rw [map_neg, LinearMap.neg_apply, Units.smul_def, LinearMap.map_smul₂, hy, smul_zero,
    neg_zero, AddChar.map_zero_eq_one]

private theorem restrict_phase {M : Type} [NormedAddCommGroup M] [NormedSpace F M]
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E)
    (β₀ : LinearMap.BilinForm F (M × E)) (z : E) (h : ∀ y, β₀ (0,z) y = β z y.2)
    (v : E) (c : Fˣ) : inversePhase ψ β₀ (0,z) c (0,v) = inversePhase ψ β z c v := by
  rw [Units.ext_iff]
  change ψ.complex (β₀ (-((c ^ 2)⁻¹ • (0,z))) (0,v)) = ψ.complex (β (-((c ^ 2)⁻¹ • z)) v)
  simp only [map_neg, LinearMap.neg_apply, Units.smul_def, LinearMap.map_smul₂, h]

variable [ProperSpace F] [FiniteDimensional F E] [IsUltrametricDist F] [CharZero F]

omit [CharZero F] in
private theorem neighborhood (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E)
    (z : E) : W ψ β z ∈ 𝓝 (0 : E) := by
  have hl := isLocallyConstant_of_continuous_addChar _ ψ.continuous_complex
  have h := (hl.comp_continuous (β (-z)).continuous_of_finiteDimensional).eventually_eq 0
  change ∀ᶠ y in 𝓝 (0 : E), ψ.complex (β (-z) y) = 1
  simpa [Function.comp_def] using h

set_option maxHeartbeats 750000 in
private theorem coordinates
    {N : Type w} [NormedRing N] [NormedAlgebra F N] [CompleteSpace N] [IsUltrametricDist N]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (i : E →L[F] N) (ρ : G →* N) (e : OpenPartialHomeomorph E G)
    (b : E →+ E →+ E) (q : E →L[F] E) (L R : AddSubgroup E)
    (t : ℕ → Fˣ) (S : Set E) (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F E) (z : E)
    (U Q : Fˣ → Subgroup G) (χ : ∀ c, U c →* ℂˣ) (a : Fˣ → G)
    (hi : Topology.IsEmbedding i) (hρ : Function.Injective ρ) (he : 0 ∈ e.source)
    (hexp : ∀ x ∈ e.source, ρ (e x) = exp (i x))
    (hb : ∀ x y, i (b x y) = i x * i y - i y * i x)
    (ho : IsOpen (L : Set E)) (hc : IsCompact (L : Set E))
    (hqq : ∀ x, q (q x) = q x) (hq : ∀ x ∈ L, q x ∈ L) (hr : ∀ y ∈ R, q y = 0)
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) (hS : IsCompact S)
    (hd : ∀ c : Fˣ, ∀ m, (∀ y ∈ scaledSubgroup L c, inversePhase ψ β z c (b m y) = 1) ↔
      m ∈ scaledSubgroup L c ⊔ R)
    (hzero : ∀ y, q y = 0 → β z y = 0)
    (hdir : ∀ᶠ y in 𝓝 (0 : E), ∀ c : Fˣ,
      let g := a c * e y * (a c)⁻¹
      (g ∈ U c ↔ q y = y) ∧ (g ∈ Q c ↔ q y = 0) ∧
      ∀ u : U c, g = u.val → (χ c u)⁻¹ = inversePhase ψ β z c y) :
    ∀ᶠ n in atTop, ∃ (K : OpenSubgroup G) (M I : AddSubgroup E),
      WhittakerCoordinates (U (t n)) (χ (t n)) (Q (t n)) K (a (t n)) e (scaledSubgroup L (t n))
        M R I b (inversePhase ψ β z (t n)) ∧ t n • S ⊆ (M : Set E) := by
  let := FiniteDimensional.proper F E
  have h := exponentialCoordinates i ρ e b q L R t (W ψ β z) S hi hρ he hexp hb ho hc hqq hq hr
    ht (neighborhood ψ β z) hS
  filter_upwards [h, TwistedLattice.shrink hc ht hdir] with n hn hlocal
  have good := fun y (hy : y ∈ scaledSubgroup L (t n)) =>
    hlocal (Set.mem_smul_set_iff_inv_smul_mem.mpr hy) (t n)
  exact hn _ _ _ _ _ (hd (t n)) (conductor ψ β z (t n))
    (fun y hy => (good y hy).1) (fun y hy => (good y hy).2.1) (fun y hy => (good y hy).2.2)
    (fun y _ hy => vanishing ψ β z y (t n) (hzero y hy))

omit [FiniteDimensional F E] [ProperSpace F] [IsUltrametricDist F] [CharZero F] in
private theorem at_one {L : AddSubgroup E} (p : E →L[F] E)
    (h : ∀ y ∈ scaledSubgroup L (1 : Fˣ), p y ∈ scaledSubgroup L (1 : Fˣ)) :
    ∀ y ∈ L, p y ∈ L := by
  intro y hy
  have h1 : y ∈ scaledSubgroup L (1 : Fˣ) := by change (1 : Fˣ)⁻¹ • y ∈ L; simpa
  have h2 := h y h1
  change (1 : Fˣ)⁻¹ • p y ∈ L at h2
  simpa using h2

omit [IsUltrametricDist F] in
private theorem doubled {M : Type} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M]
    (L : AddSubgroup (M × E)) (ho : IsOpen (L : Set (M × E))) (hc : IsCompact (L : Set (M × E))) :
    let D := (AddMonoidHom.id M + AddMonoidHom.id M).prodMap (AddMonoidHom.id E)
    IsOpen (L.map D : Set (M × E)) ∧ IsCompact (L.map D : Set (M × E)) := by
  intro D
  let Δ : (M × E) ≃ₗ[F] (M × E) :=
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : F) two_ne_zero)).prodCongr (LinearEquiv.refl F E)
  have heq : (D : M × E → M × E) = Δ := by
    funext v
    change (v.1 + v.1, v.2) = ((2 : F) • v.1,v.2)
    rw [two_smul]
  change IsOpen (D '' (L : Set (M × E))) ∧ IsCompact (D '' (L : Set (M × E)))
  rw [heq]
  exact ⟨Δ.toContinuousLinearEquiv.isOpenMap _ ho, hc.image Δ.toContinuousLinearEquiv.continuous⟩

private theorem pullback {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] (ι : H →* G) (g : G)
    (U Q : Subgroup G) (χ : U →* ℂˣ) (hi : Continuous ι)
    (hu : IsClosed (U : Set G)) (hq : IsClosed (Q : Set G)) (hχ : IsLocallyConstant χ) :
    let x := (MulAut.conj g).toMonoidHom.comp ι
    IsClosed (U.comap x : Set H) ∧ IsClosed (Q.comap x : Set H) ∧
      IsLocallyConstant (χ.comp (x.subgroupComap U)) := by
  intro x
  have hx : Continuous x := (continuous_const.mul hi).mul continuous_const
  have hxu : Continuous (x.subgroupComap U) :=
    (hx.comp continuous_subtype_val).subtype_mk _
  exact ⟨hu.preimage hx, hq.preimage hx, hχ.comp_continuous hxu⟩

end ExponentialFiltration

open ExponentialFiltration in
set_option maxHeartbeats 4300000 in
set_option maxRecDepth 3400 in
theorem exponentialFiltration : ExponentialFiltrationStatement.{g,h,w,o,k} := by
  intro F _ _ _ _ _ _ X Y T _ _ _ _ _  _ _ _ _ _ _  _ _ _ _ _ _ _ _
    G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ N _ _ _ _ θ ι e f i ρ b b' ψ z γ hs hn β hs' hn'
    β₀ d d' q U Q χ a D C l p hβ m δ r hθ hθθ hi hcι hι hemb hρ he hexp hθe hf hfe
    hb hb' hres hpair hsplit hsk hpol hqq hsk' hpol' hker hker' hzero hdim
    hu hQ hχ hθu hθq hθa hC hD hdir hbounds hcon
  obtain ⟨hadd, hO', hO⟩ := exponentialBounds i ρ e hemb hρ he hexp
  obtain ⟨A, B, Z, hao, hac, hbo, hbc, hzo, hzc, hlat⟩ :=
    twistedDuality ψ hs hn hs' hn' d d' q hsk hpol hqq hsk' hpol'
  let L := (A.prod B).prod Z
  let dbl := (AddMonoidHom.id (X × Y) + AddMonoidHom.id (X × Y)).prodMap (AddMonoidHom.id T)
  let Λ := L.map dbl
  have hLc : IsCompact (L : Set ((X × Y) × T)) := (hac.prod hbc).prod hzc
  have hLo : IsOpen (L : Set ((X × Y) × T)) := (hao.prod hbo).prod hzo
  obtain ⟨hΛo, hΛc⟩ := doubled (F := F) L hLo hLc
  let π : ((X × Y) × T) →L[F] ((X × Y) × T) :=
    ((ContinuousLinearMap.fst F X Y).prod (0 : (X × Y) →L[F] Y)).prodMap q
  have hππ : ∀ y, π (π y) = π y := by
    intro y
    change ((y.1.1,(0 : Y)),q (q y.2)) = ((y.1.1,0),q y.2)
    rw [hqq]
  obtain ⟨s, S, hs0, hcS, ht, hcontrol⟩ := chartContraction e a D U Q π Λ C he hadd.2.1
    hΛo hΛc hC hD (hdir.mono fun y h t => ⟨(h t).1,(h t).2.1⟩) hbounds hcon
  let t := fun n : ℕ => s ^ n
  refine ⟨Z, s, hzo, hzc, hs0, ht, fun c => (hlat c).2.2.1, ?_⟩
  intro μ _ _ ν _ _ V P u _ dT O _ Γ r₀ hpush hfib hv hopen hconj htarget hint hvol
    hreg hlow hsr hsl hpatch
  let R := (LinearMap.ker d).toAddSubgroup.prod (LinearMap.ker d').toAddSubgroup
  have hπR : ∀ y ∈ R, π y = 0 := by
    rintro ⟨v,w⟩ h
    change ((v.1,(0 : Y)),q w) = ((0,0),0)
    rw [hker v h.1, hker' w h.2]
  have hvan : ∀ y, π y = 0 → β₀ (0,z) y = 0 := by
    intro y hy
    rw [hres]
    exact hzero _ (congrArg Prod.snd hy)
  have hchart := coordinates i ρ e b π Λ R t S ψ β₀ (0,z) (fun _ => U) (fun _ => Q)
    (fun _ => χ) a hemb hρ he hexp hb hΛo hΛc hππ (at_one π (hlat 1).1) hπR ht hcS
    (fun c => ((hlat c).2.2.2 z b' hpair).2 β₀ b hsplit) hvan hdir
  obtain ⟨K, hK⟩ := chooseSeq hchart
  obtain ⟨hex, hcof, hstep⟩ := hcontrol K (hK.mono fun n h => by
    obtain ⟨M,I,h,_⟩ := h
    exact h.image)
  -- Restrict the exponential realization to the fixed summand.
  let j := ContinuousLinearMap.inr F (X × Y) T
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.of_leftInverse (fun _ => rfl : Function.LeftInverse Prod.snd j)
      continuous_snd j.continuous
  have hexp' : ∀ v ∈ f.source, (ρ.comp ι) (f v) = exp ((i.comp j) v) := by
    intro v hv
    change ρ (ι (f v)) = exp (i (0,v))
    rw [(hfe v hv).2, hexp _ (hfe v hv).1]
  have hbr : ∀ v w, (i.comp j) (b' v w) = (i.comp j) v * (i.comp j) w - (i.comp j) w * (i.comp j) v := by
    intro v w
    change i (0,b' v w) = i (0,v) * i (0,w) - i (0,w) * i (0,v)
    rw [← hb', hb]
  let x (c : Fˣ) : H →* G := (MulAut.conj (a c)).toMonoidHom.comp ι
  let U' (c : Fˣ) := U.comap (x c)
  let Q' (c : Fˣ) := Q.comap (x c)
  let χ' (c : Fˣ) : U' c →* ℂˣ := χ.comp ((x c).subgroupComap U)
  have hdir' : ∀ᶠ v in 𝓝 (0 : T), ∀ c : Fˣ,
      let g := (1 : H) * f v * (1 : H)⁻¹
      (g ∈ U' c ↔ q v = v) ∧ (g ∈ Q' c ↔ q v = 0) ∧
      ∀ u : U' c, g = u.val → (χ' c u)⁻¹ = inversePhase ψ β z c v := by
    have hj0 : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [f.open_source.mem_nhds hf,hj0.eventually hdir] with v hv hv' c
    simp only [inv_one, one_mul, mul_one]
    have heq : x c (f v) = a c * e (j v) * (a c)⁻¹ := by
      change a c * ι (f v) * (a c)⁻¹ = _
      rw [(hfe v hv).2]
      rfl
    have hpos : p (j v) = j v ↔ q v = v := by
      change (((0 : X), (0 : Y)), q v) = ((0,0),v) ↔ _
      simp
    have hneg : p (j v) = 0 ↔ q v = 0 := by
      change (((0 : X), (0 : Y)), q v) = ((0,0),0) ↔ _
      simp
    refine ⟨?_,?_,?_⟩
    · change x c (f v) ∈ U ↔ _
      rw [heq, (hv' c).1, hpos]
    · change x c (f v) ∈ Q ↔ _
      rw [heq, (hv' c).2.1, hneg]
    · intro u hu
      rw [← restrict_phase ψ β β₀ z hres v c]
      exact (hv' c).2.2 ((x c).subgroupComap U u) (heq.symm.trans (congrArg (x c) hu))
  have hfixed := coordinates (i.comp j) (ρ.comp ι) f b' q Z (LinearMap.ker d').toAddSubgroup t
    ∅ ψ β z U' Q' χ' (fun _ => 1) (hemb.comp hj) (hρ.comp hi) hf hexp' hbr hzo hzc hqq
    (at_one q (hlat 1).2.1) (fun v hv => hker' v hv) ht isCompact_empty
    (fun c => ((hlat c).2.2.2 z b' hpair).1) hzero hdir'
  have hresf : ∀ᶠ v in 𝓝 (0 : T), ι (f v) = e (0,v) :=
    (f.open_source.eventually_mem hf).mono fun v hv => (hfe v hv).2
  have htests := twistedFiltration μ ν θ ι V P e f A B Z t l ρ (W ψ β₀ (0,z)) U Q χ K
    u ψ hs' hn' dT Γ r₀ z hpush hfib hv hθ hθθ hi hι hadd hθe hf hresf hac hao hbc hbo hzc hzo
    ht hdim (neighborhood ψ β₀ (0,z)) hO' hO hu hQ hχ hθu hθq hcι hopen hconj htarget hint
    hreg hlow hsr hsl hpatch hex hcof
  suffices h : ∃ B : ℕ → CompactType μ, (∀ᶠ n in atTop, (B n).K = K n) ∧
      CompactType.Approximates B U χ ∧ CompactType.Stable B ∧ (∀ᶠ n in atTop, (B n).Invariant θ) ∧
      0 < r ∧ IsolatesCompact Γ (pairingFourierSB ψ hs' hn' dT) (tensorLift f P u) θ B r₀ r by
    obtain ⟨B,_,hB⟩ := h
    exact ⟨B,hB⟩
  apply htests
  filter_upwards [hK,hfixed,hstep,hvol,TwistedLattice.shrink hLc ht hdir] with n hn hn' hstepn hvn hloc
  obtain ⟨M,I,hcoord,hS⟩ := hn
  obtain ⟨K',M',I',hcoord',_⟩ := hn'
  obtain ⟨hup,hdown,hnext⟩ := hstepn
  obtain ⟨hu',hq',hχ'⟩ := pullback ι (a (t n)) U Q χ hcι hu hQ hχ
  refine ⟨hup,hdown,a (t n),M,R,I,b,inversePhase ψ β₀ (0,z) (t n),π.toLinearMap.toAddMonoidHom,
    U' (t n),Q' (t n),χ' (t n),K',M',(LinearMap.ker d').toAddSubgroup,I',b',hθa _,hcoord,
    conductor ψ β₀ (0,z) (t n),?_,?_,(hlat (t n)).1,hπR,?_,?_,hu',hq',hχ',hcoord',?_,?_,?_⟩
  · intro y hy
    have h : ((y, (0 : Y)), (0 : T)) ∈ L := ⟨⟨hy,B.zero_mem⟩,Z.zero_mem⟩
    apply ((hloc (Set.smul_mem_smul_set h) (t n)).1).mpr
    simp [p]
  · intro y hy
    have h : (((0 : X), y), (0 : T)) ∈ L := ⟨⟨A.zero_mem,hy⟩,Z.zero_mem⟩
    apply ((hloc (Set.smul_mem_smul_set h) (t n)).2.1).mpr
    simp [p]
  · exact fun v h => (hloc h (t n)).1.mp
  · intro y hy
    obtain ⟨v,hv,hqv,heq⟩ := hnext y hy
    exact ⟨v,hS hv,hqv,heq⟩
  · exact fun y => ⟨(x (t n)).subgroupComap U y,rfl,rfl⟩
  · exact fun _ h => h
  · have hset : (K' : Set H) = f '' (scaledSubgroup Z (t n) : Set T) := by
      ext y
      simpa using hcoord'.image y
    rw [hset]
    exact hvn

end Langlands.Endoscopy.Generic
