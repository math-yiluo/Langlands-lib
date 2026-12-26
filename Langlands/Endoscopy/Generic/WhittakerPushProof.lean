import Langlands.Endoscopy.Generic.WhittakerPush
import Langlands.Endoscopy.Generic.ChartPushProof
import Langlands.Endoscopy.Generic.WhittakerLevelProof

/-! # The two Whittaker tests in a twisted compact push -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Filter Tempered Hecke.TestFunction Set
open scoped Pointwise _root_.Topology Asymptotics
universe g h w
namespace WhittakerPush

private theorem compare {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {μ : Measure G} {ν : Measure H} {C : CompactType μ} {c : CompactType ν}
    {U Q : Subgroup G} {χ : U →* ℂˣ} {U' Q' : Subgroup H} {χ' : U' →* ℂˣ}
    (φ : H →* G) (hC : C.Factored U χ Q) (hc : c.Factored U' χ' Q')
    (hφ : ∀ j ∈ c.K, φ j ∈ C.K) (hu : ∀ u : U', ∃ v : U, v.val = φ u ∧ χ v = χ' u)
    (hq : ∀ j ∈ Q', φ j ∈ Q) (j : c.K) (k : C.K) (he : k.val = φ j) : C.η k = c.η j := by
  obtain ⟨u,p,hu',hp,hj⟩ := hc.1 j
  obtain ⟨v,hv,hχ⟩ := hu u
  let q : Q := ⟨_,hq p p.property⟩
  have hv' : v.val ∈ C.K := hv.symm ▸ hφ u hu'
  have hq' : q.val ∈ C.K := hφ p hp
  have hj' : j = (⟨_,hu'⟩ : c.K) * ⟨_,hp⟩ := Subtype.ext hj
  have hk : k = (⟨_,hv'⟩ : C.K) * ⟨_,hq'⟩ := Subtype.ext (by
    change k.val = v.val * φ p
    rw [he,hj,map_mul,hv])
  rw [hk,hj',map_mul,map_mul,hC.2.1 v hv',hC.2.2 q hq',hc.2.1 u hu',hc.2.2 p hp,hχ]

private theorem chart {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {C : CompactType μ} {U Q : Subgroup G} {χ : U →* ℂˣ}
    {K : OpenSubgroup G} {a : G} {E : Type} [AddCommGroup E] [TopologicalSpace E]
    {e : OpenPartialHomeomorph E G} {B M R I : AddSubgroup E}
    {b : E →+ E →+ E} {α : AddChar E ℂˣ}
    (h : WhittakerCoordinates U χ Q K a e B M R I b α)
    (hK : C.K = K) (hf : C.Factored U χ Q) : BracketChart C a e B M R I b α := by
  subst K
  refine ⟨h.isOpen,h.compact,h.half,h.skew,h.dual,h.error,h.inverse,h.image,?_,h.linearize⟩
  intro x hx hd k hk
  obtain ⟨u,p,hu,hp,he⟩ := hf.1 k
  have he' : k = (⟨_,hu⟩ : C.K) * ⟨_,hp⟩ := Subtype.ext he
  rw [he',map_mul,hf.2.1 u hu,hf.2.2 p hp,mul_one]
  exact h.deep x hx hd u p hu hp (he.symm.trans hk)

private theorem shape {G : Type g} [Group G] [TopologicalSpace G]
    {U Q : Subgroup G} {χ : U →* ℂˣ} {K : OpenSubgroup G} {a : G}
    {E : Type} [AddCommGroup E] [TopologicalSpace E] {e : OpenPartialHomeomorph E G}
    {B M R I : AddSubgroup E} {b : E →+ E →+ E} {α : AddChar E ℂˣ}
    (h : WhittakerCoordinates U χ Q K a e B M R I b α) :
    (K : Set G) = MulAut.conj a '' (e '' (B : Set E)) := by
  ext g
  let x := MulAut.conj a
  constructor
  · intro hg
    refine ⟨x.symm g,(h.image _).mp ?_,x.apply_symm_apply g⟩
    change x (x.symm g) ∈ K
    rwa [x.apply_symm_apply]
  · rintro ⟨y,hy,rfl⟩
    exact (h.image y).mpr hy

end WhittakerPush

open WhittakerPush in
set_option maxHeartbeats 1800000 in
theorem whittakerPush : WhittakerPushStatement.{g,h,w} := by
  intro F _ _ _ _ _ X Y T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ μ _ _ ν _ θ ι V P e f A B Z t d N _ ρ W U Q χ L D m δ r
    hpush hfib hv hθ hθθ hi hι he hθe hf hfe ha ha' hb hb' hz hz' ht hd hw hO' hO
    hu hq hχ hθu hθq
  let Δ : ((X × Y) × T) ≃ₗ[F] ((X × Y) × T) :=
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : F) two_ne_zero)).prodCongr (LinearEquiv.refl F T)
  have hΔ : (L.map D : Set ((X × Y) × T)) = Δ '' (L : Set ((X × Y) × T)) := by
    have heq : (Δ : (X × Y) × T → (X × Y) × T) = D := by
      funext v
      change ((2 : F) • v.1,v.2) = (v.1 + v.1,v.2)
      rw [two_smul]
    rw [heq]
    rfl
  have hc : IsCompact (L.map D : Set ((X × Y) × T)) := by
    rw [hΔ]
    exact ((ha.prod hb).prod hz).image Δ.toContinuousLinearEquiv.continuous
  have ho : IsOpen (L.map D : Set ((X × Y) × T)) := by
    rw [hΔ]
    exact Δ.toContinuousLinearEquiv.isOpenMap _ ((ha'.prod hb').prod hz')
  obtain ⟨s,hs,hlevel⟩ := whittakerLevel μ e (L.map D) W t ρ hc ho hw ht hO'
  have hmain := chartPush μ ν θ ι V P e f A B Z t d ρ s U Q χ hpush hfib hv hθ hθθ hi hι he
    hθe hf hfe ha ha' hb hb' hz hz' ht hd hs hO hθu hθq
  filter_upwards [hlevel,hmain,TwistedLattice.shrink hz ht hfe] with n hlevel' hmain' hfn
  intro Bₙ Zₙ a K M R I b α q U' Q' χ' K' M' R' I' b' α' x hθa h hα hU hQ hqB hqR hfix
    hu' hq' hχ' h' huι hqι
  obtain ⟨C,hK,hC,_,hkill,hinter⟩ := hlevel' U Q χ K a M R I b α hu hq hχ h hα
  obtain ⟨c,hK',hc',hcchart⟩ := h'.compactType ν hu' hq' hχ'
  have hB : (Bₙ : Set ((X × Y) × T)) = t n • (L.map D : Set ((X × Y) × T)) := by
    ext p
    rw [mem_smul_set_iff_inv_smul_mem]
    rfl
  have hZ : (Zₙ : Set T) = t n • (Z : Set T) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem]
    rfl
  have hcK : (c.K : Set H) = f '' (t n • (Z : Set T)) := by
    rw [hK',← hZ]
    ext j
    simpa using h'.image j
  have hφ (j : H) (hj : j ∈ c.K) : x (ι j) ∈ C.K := by
    obtain ⟨z,hz₀,rfl⟩ := (Set.ext_iff.mp hcK _).mp hj
    rw [hK,show ι (f z) = e (0,z) from hfn hz₀]
    apply (h.image _).mpr
    refine ⟨(0,z),?_,rfl⟩
    rw [hB]
    obtain ⟨w,hw',rfl⟩ := hz₀
    have heq : D ((0,0),w) = (0,w) := by
      change ((0 : X × Y) + 0,w) = ((0 : X × Y),w)
      rw [zero_add]
    refine ⟨_,⟨((0,0),w),⟨⟨A.zero_mem,B.zero_mem⟩,hw'⟩,rfl⟩,?_⟩
    change t n • D ((0,0),w) = (0,t n • w)
    rw [heq,Prod.smul_mk,smul_zero]
  have htest := hmain' a C c hθa (by rw [hK,shape h,hB]; rfl) hcK hC hU hQ
  have hint : ∀ g ∈ e '' (t n • (L : Set ((X × Y) × T))),
      x g ∈ U → C.Intertwines (x g) → x g ∈ C.K := by
    rintro _ ⟨v,hv',rfl⟩ heU
    apply hinter q hqB hqR v _ (hfix _ hv' heU)
    change v + v ∈ (Bₙ : Set ((X × Y) × T))
    rw [hB]
    obtain ⟨⟨p,z⟩,hpz,rfl⟩ := hv'
    refine ⟨_,⟨(p,z+z),⟨hpz.1,Z.add_mem hpz.2 hpz.2⟩,rfl⟩,?_⟩
    change t n • D (p,z+z) = t n • (p,z) + t n • (p,z)
    rw [← smul_add]
    rfl
  obtain ⟨hθC,htest'⟩ := htest hint hkill
    (WhittakerPush.compare (x.toMonoidHom.comp ι) hC hc' hφ huι hqι)
  refine ⟨C,c,hK,hK',hC,hθC,?_,?_,htest'⟩
  · obtain ⟨_,_,hfull⟩ := bracketPhase C a e Bₙ M R I b α (chart h hK hC)
    exact hfull q hqB hqR
  · obtain ⟨hphase,_,_⟩ := bracketPhase c 1 f Zₙ M' R' I' b' α' hcchart
    have hpb : pullback (Distribution.conjugationHomeomorph (1 : H)) c.f = c.f := by
      ext j
      simp [pullback_apply]
    rwa [hpb,hK'] at hphase

end Langlands.Endoscopy.Generic
