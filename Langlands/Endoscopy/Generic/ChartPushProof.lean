import Langlands.Endoscopy.Generic.ChartPush
import Langlands.Endoscopy.Generic.ChartCommutatorProof
import Langlands.Endoscopy.Generic.FactoredPushProof
import Langlands.Endoscopy.Generic.LatticeQuotientProof

/-! # From a split chart to the compact tensor identity -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter Set Hecke.TestFunction
open scoped Pointwise _root_.Topology Asymptotics commutatorElement
universe g h w
namespace ChartPush

private theorem volume {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (a : G) (S : Set G) : μ.real (MulAut.conj a '' S) = μ.real S := by
  have h : (MulAut.conj a) ⁻¹' (MulAut.conj a '' S) = S :=
    preimage_image_eq _ (MulAut.conj a).injective
  conv_rhs => rw [← h]
  rw [measureReal_def,measureReal_def]
  change (μ (MulAut.conj a '' S)).toReal =
    (μ ((fun g => a * g) ⁻¹' ((fun g => g * a⁻¹) ⁻¹' (MulAut.conj a '' S)))).toReal
  rw [measure_preimage_mul,measure_preimage_mul_right]

private theorem fixed {F : Type} [NontriviallyNormedField F] [CharZero F]
    {M T : Type} [NormedAddCommGroup M] [NormedSpace F M]
    [NormedAddCommGroup T] [NormedSpace F T]
    {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    {θ : MulAut G} {ι : H →* G} (hi : Function.Injective ι) (hι : ∀ j, θ (ι j) = ι j)
    {e : OpenPartialHomeomorph (M × T) G} {f : OpenPartialHomeomorph T H}
    (he : ChartAddition F e) (hθ : ∀ᶠ p in 𝓝 (0 : M × T), θ (e p) = e (-p.1,p.2))
    (hf : 0 ∈ f.source) (hfe : ∀ᶠ z in 𝓝 (0 : T), ι (f z) = e (0,z))
    {V : Set H} (hv : V ∈ 𝓝 (1 : H)) (A : AddSubgroup M) (Z : AddSubgroup T)
    (ha : IsCompact (A : Set M)) (hz : IsCompact (Z : Set T)) {t : ℕ → Fˣ}
    (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, f '' (t n • (Z : Set T)) ⊆ V ∧
      ∀ j : H, ι j ∈ e '' (t n • ((A : Set M) ×ˢ (Z : Set T))) ↔ j ∈ f '' (t n • (Z : Set T)) := by
  have h0 : f 0 = 1 := hi (hfe.self_of_nhds.trans (he.2.1.trans (map_one ι).symm))
  have hv' : f ⁻¹' V ∈ 𝓝 (0 : T) := (f.continuousAt hf) (by rwa [h0])
  filter_upwards [TwistedLattice.shrink hz ht hv',TwistedLattice.shrink hz ht hfe,
    TwistedLattice.shrink (ha.prod hz) ht hθ,
    TwistedLattice.shrink (ha.prod hz) ht (e.open_source.mem_nhds he.1)] with n hvn hfn hθn hs
  refine ⟨image_subset_iff.mpr hvn,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨⟨x,z⟩,⟨hx,hz'⟩,rfl⟩,heq⟩
    have hxz : (t n • x,t n • z) ∈ t n • ((A : Set M) ×ˢ (Z : Set T)) := ⟨_,⟨hx,hz'⟩,rfl⟩
    have hxz' : (-(t n • x),t n • z) ∈ t n • ((A : Set M) ×ˢ (Z : Set T)) :=
      ⟨(-x,z),⟨A.neg_mem hx,hz'⟩,by simp [Prod.smul_mk,Units.smul_def]⟩
    change e (t n • x,t n • z) = ι j at heq
    have hneg : -(t n • x) = t n • x := congrArg Prod.fst (e.injOn (hs hxz') (hs hxz)
      ((hθn hxz).symm.trans (by rw [heq,hι])))
    have hx0 : t n • x = 0 := by
      have hh : (2 : F) • (t n • x) = 0 := by
        rw [two_smul]
        exact (congrArg (· + t n • x) hneg.symm).trans (neg_add_cancel _)
      exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
    have htz : t n • z ∈ t n • (Z : Set T) := ⟨_,hz',rfl⟩
    rw [hx0] at heq
    exact ⟨_,htz,hi ((hfn htz).trans heq)⟩
  · rintro ⟨_,⟨z,hz',rfl⟩,rfl⟩
    refine ⟨_,⟨((0 : M),z),⟨A.zero_mem,hz'⟩,rfl⟩,?_⟩
    change e (t n • ((0 : M),z)) = _
    rw [Prod.smul_mk,smul_zero]
    exact (hfn (show t n • z ∈ t n • (Z : Set T) from ⟨_,hz',rfl⟩)).symm

end ChartPush

set_option maxHeartbeats 1400000 in
theorem chartPush : ChartPushStatement.{g,h,w} := by
  intro F _ _ _ _ _ X Y T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ μ _ _ ν _ θ ι V P e f A B Z t d N _ ρ b U Q χ L D m δ r
    hpush hfib hv hθ hθθ hi hι he hθe hf hfe ha ha' hb hb' hz hz' ht hd hpos hO hu hq
  let Λ := (A.prod B).prod Z
  have hΛ : IsCompact (Λ : Set ((X × Y) × T)) := (ha.prod hb).prod hz
  have ho : IsOpen (Λ : Set ((X × Y) × T)) := (ha'.prod hb').prod hz'
  have hδ : 0 < δ := pow_pos (NNReal.coe_pos.mpr distribHaarChar_pos) _
  have h1 := latticeQuotient μ θ e A B Z t d he hθe ha ha' hb hb' hz hz' ht hd
  have h2 := chartCommutator μ θ e Λ t ρ b he hθe hΛ ho (fun _ hp => ⟨hp.1,Z.zero_mem⟩) ht hpos hO
  have h3 := ChartPush.fixed hi hι he hθe hf hfe hv (A.prod B) Z (ha.prod hb) hz ht
  filter_upwards [h1,h2,h3] with n hlat hcom hfix
  obtain ⟨J,K,hJ,hK,hJc,_,hKJ,hvol,hfixed,hdef,R,S,_,_,_,_,p,_,hker,hr,hs,hindex⟩ := hlat
  intro a C c x hθa hC hc hfac hU hQ hint hkill hchar
  rw [← hK] at hC
  have hmem (g : G) : x g ∈ C.K ↔ g ∈ K := by
    change x g ∈ (C.K : Set G) ↔ _
    rw [hC]
    exact x.injective.mem_set_image
  let y : K →* C.K := (x.toMonoidHom.comp K.toSubgroup.subtype).codRestrict C.K
    (fun k => (hmem k).mpr k.property)
  have hy (k : K) : (y k).val = x k := rfl
  have hsurj (k : C.K) : ∃ j : K, y j = k := by
    obtain ⟨g,hg,heq⟩ := (Set.ext_iff.mp hC _).mp k.property
    exact ⟨⟨_,hg⟩,Subtype.ext heq⟩
  let z := x.toMonoidHom.comp J.toSubgroup.subtype
  have hx (k : C.K) : ∃ g : J, z g = k.val := by
    obtain ⟨j,rfl⟩ := hsurj k
    exact ⟨⟨_,hKJ j.property⟩,rfl⟩
  have hcomm (g : G) : θ (x g) = x (θ g) := by
    change θ (a * g * a⁻¹) = a * θ g * a⁻¹
    rw [map_mul,map_mul,map_inv,hθa]
  have hdef' (g : J) : z g * (θ (z g))⁻¹ ∈ C.K := by
    change x g * (θ (x g))⁻¹ ∈ C.K
    rw [hcomm,← map_inv,← map_mul,hmem]
    exact hdef _ g.property
  let η := C.η.comp y
  have hinv (j k : K) (hjk : θ j = k.val) : η j = η k := by
    obtain ⟨l,hl,hη⟩ := FactoredPush.invariant hx hdef' hfac hu hq (y j)
    have h : l = y k := Subtype.ext (by rw [hl,hy,hcomm,hjk,hy])
    exact hη.symm.trans (congrArg C.η h)
  have hbnd (k : K) (hk : ‖ρ k - 1‖ ≤ b * ‖(t n : F)‖ ^ 2) : η k = 1 := by
    apply hkill (y k)
    rwa [hy,x.symm_apply_apply]
  obtain ⟨hpair,htriple⟩ := hcom K.toSubgroup η hK hinv hbnd
  have hj (g : J) : g.val ∈ e '' (t n • L) := (Set.ext_iff.mp hJ _).mp g.property
  have hpre (j : H) : ι j ∈ J ↔ j ∈ c.K := by
    change ι j ∈ (J : Set G) ↔ j ∈ (c.K : Set H)
    rw [hJ,hc]
    exact hfix.2 j
  have hjk (j : c.K) : ι j ∈ K := hfixed _ ((hpre _).mpr j.property) (hι _)
  refine factoredPush μ ν θ ι V δ (m ^ d) P J C c a p U Q χ hpush hfib hθ hθθ hθa hι hJc
    (hc.symm ▸ hfix.1) hpre ?_ hx (fun g => (hker g).trans (hmem g).symm) hdef' ?_ ?_ hδ hindex
    hfac hu hq (fun g => hint _ (hj g)) ?_ ?_ ?_
  · rw [hC,ChartPush.volume μ a,hvol]
  · intro i
    obtain ⟨g,u,hu',hg,hg'⟩ := hr i
    refine ⟨g,hg',?_⟩
    change x g ∈ U
    rw [hg]
    exact hU _ hu'
  · intro i
    obtain ⟨g,u,hu',hg,hg'⟩ := hs i
    refine ⟨g,hg',?_⟩
    change x g ∈ Q
    rw [hg]
    exact hQ _ hu'
  · intro j
    exact ⟨y ⟨_,hjk j⟩,rfl,hchar j _ rfl⟩
  · intro g j l hl
    obtain ⟨k,rfl⟩ := hsurj l
    refine hpair _ (hj g) ⟨_,hjk j⟩ k (hι _) (x.injective ?_)
    rw [map_commutatorElement]
    exact hl
  · intro g h k l hl
    obtain ⟨u,rfl⟩ := hsurj k
    obtain ⟨v,rfl⟩ := hsurj l
    refine htriple _ (hj g) _ (hj h) u v (x.injective ?_)
    rw [map_commutatorElement,map_commutatorElement]
    exact hl

end Langlands.Endoscopy.Generic
