import Langlands.Shimura.Unitary.HarrisClozelMatchingMass
import Langlands.Shimura.Unitary.HarrisClozelNearbyClasses
import Langlands.Topology.LocallyProfiniteProof

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Set Filter Topology
namespace Langlands.Shimura.ClozelPadicPlace.RegularSlice
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

private theorem saturate {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {L : OpenSubgroup X} (hL : IsCompact (L : Set X)) {a : X} {P : X → Prop}
    (hp : ∀ᶠ x in 𝓝 a, P x) (hi : ∀ x, P x → ∀ l ∈ L, P (l⁻¹ * x * l)) :
    ∃ W : Set X, IsOpen W ∧ IsCompact W ∧ a ∈ W ∧
      (∀ u ∈ W, ∀ l ∈ L, l⁻¹ * u * l ∈ W) ∧ ∀ u ∈ W, P u := by
  obtain ⟨V, ha, ho, hc, hv⟩ :=
    Langlands.Topology.hasCompactOpenNeighborhoodBasis_of_mathlib a {x | P x} hp
  let W := (fun z : X × X => z.1⁻¹ * z.2 * z.1) '' ((L : Set X) ×ˢ V)
  have hw : IsCompact W := (hL.prod hc).image
    ((continuous_fst.inv.mul continuous_snd).mul continuous_fst)
  refine ⟨W, isOpen_iff_mem_nhds.mpr ?_, hw, ⟨(1,a), ⟨L.one_mem, ha⟩, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨⟨l,x⟩, ⟨hl,hx⟩, rfl⟩
    exact Filter.mem_of_superset (((Homeomorph.mulLeft l⁻¹).trans
      (Homeomorph.mulRight l)).isOpenMap V ho |>.mem_nhds ⟨x,hx,rfl⟩) (by
        rintro _ ⟨v,hv,rfl⟩
        exact ⟨(l,v), ⟨hl,hv⟩, rfl⟩)
  · rintro _ ⟨⟨l,x⟩, ⟨hl,hx⟩, rfl⟩ k hk
    exact ⟨(l*k, x), ⟨L.mul_mem hl hk, hx⟩, by simp [mul_assoc]⟩
  · rintro _ ⟨⟨l,x⟩, ⟨hl,hx⟩, rfl⟩
    exact hi x (hv hx) l hl

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
local notation "G" => GeneralLinear n E
variable {σ : AlgebraInvolution k (Matrix (Fin n) (Fin n) E)}
local notation "θ" => σ.inverseUnits
local notation "N" => σ.twistedNorm
local notation "U" => σ.unitary
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
variable (hc : Continuous (σ.inverseUnits : GeneralLinear n E → GeneralLinear n E))
  {δ : GeneralLinear n E} (hδ : IsRegularSemisimple (σ.twistedNorm δ))
  (ha : σ.twistedNorm δ ∈ σ.unitary)
  {t : (Fin n → E) → GeneralLinear n E}
  (h1 : t (coefficients (σ.twistedNorm δ)) = 1)
  (ht : ∀ᶠ b in 𝓝 (coefficients (σ.twistedNorm δ)), ContinuousAt t b ∧
    Commute (t b) (σ.twistedNorm δ) ∧ coefficients (σ.twistedNorm δ * t b ^ 2) = b ∧
    IsRegularSemisimple (σ.twistedNorm δ * t b ^ 2))

include hc hδ ha h1 ht in
private theorem unitary_window [T2Space (GeneralLinear n E)] [LocallyCompactSpace σ.unitary]
    [TotallyDisconnectedSpace σ.unitary] (y : G) {L : OpenSubgroup U}
    (hL : IsCompact (L : Set U)) :
    let s (b : Fin n → E) := twistedConj θ y⁻¹ (δ * t b)
    ∃ W : Set U, IsOpen W ∧ IsCompact W ∧ (⟨N δ, ha⟩ : U) ∈ W ∧
      (∀ u ∈ W, ∀ l ∈ L, l⁻¹ * u * l ∈ W) ∧
      ∀ u ∈ W, ContinuousAt s (coefficients (u : G)) ∧ ∃ r : U,
        y⁻¹ * N (s (coefficients (u : G))) * y = (r : G) ∧ ∃ l ∈ L, l⁻¹ * r * l = u := by
  intro s
  apply saturate hL
  · let a : U := ⟨N δ, ha⟩
    let b (u : U) := coefficients (u : G)
    have hb : Tendsto b (𝓝 a) (𝓝 (coefficients (N δ))) :=
      (continuous_coefficients.comp continuous_subtype_val).tendsto a
    have ht' : Tendsto (t ∘ b) (𝓝 a) (𝓝 1) := by
      rw [← h1]; exact ht.self_of_nhds.1.tendsto.comp hb
    have hx : Tendsto (fun u : U => (u : G)) (𝓝 a) (𝓝 (N δ)) := continuous_subtype_val.tendsto a
    obtain ⟨g, hg, hg'⟩ := near_unitary hδ ha hc ht' hx (by
      filter_upwards [hb.eventually ht] with u hu
      exact ⟨hu.2.1, hu.2.2.2, hu.2.2.1, u.property⟩)
    obtain ⟨V, ho, hV⟩ := isOpen_induced_iff.mp L.isOpen
    have hv : (1 : G) ∈ V := show (1 : U) ∈ Subtype.val ⁻¹' V by rw [hV]; exact L.one_mem
    filter_upwards [hg.eventually (ho.mem_nhds hv), hg', hb.eventually ht] with u hgu hu htu
    obtain ⟨htu', hgu', he⟩ := hu
    let r : U := ⟨N δ * t (b u) ^ 2, σ.unitary.mul_mem ha (σ.unitary.pow_mem htu' 2)⟩
    let l : U := ⟨g u, hgu'⟩
    have hl : l ∈ L := by change l ∈ (L : Set U); rw [← hV]; exact hgu
    refine ⟨((continuousAt_const.mul (continuousAt_const.mul htu.1)).mul continuousAt_const),
      r, ?_, l, hl, Subtype.ext he⟩
    change y⁻¹ * N (twistedConj θ y⁻¹ (δ * t (b u))) * y = N δ * t (b u) ^ 2
    rw [σ.twistedNorm_twistedConj, norm_mul ha hδ htu.2.1 htu']; group
  · rintro x ⟨hx, r, hr, l, hl, rfl⟩ k hk
    rw [coeff_eq (unitary_conj k _).symm]
    exact ⟨hx, r, hr, l*k, L.mul_mem hl hk, by simp [mul_assoc]⟩

include hc hδ ha h1 ht in
private theorem twisted_window (y x₀ : G) (hy : twistedConj θ y x₀ = δ)
    (K : OpenSubgroup G) {W : Set U} (hW : IsOpen W) (hWa : (⟨N δ, ha⟩ : U) ∈ W) :
    let s (b : Fin n → E) := twistedConj θ y⁻¹ (δ * t b)
    ∀ᶠ x in 𝓝 x₀, (∃ r ∈ W, IsConj (N x) (r : G)) ∧
      ∃ k ∈ K, twistedConj θ k (s (coefficients (N x))) = x := by
  intro s
  let d (x : G) := twistedConj θ y x
  let b (x : G) := coefficients (N x)
  have hd : Tendsto d (𝓝 x₀) (𝓝 δ) := by
    have h : Continuous d := (continuous_const.mul continuous_id).mul continuous_const
    rw [← hy]; exact h.tendsto _
  have hb : Tendsto b (𝓝 x₀) (𝓝 (coefficients (N δ))) := by
    have h : Continuous b := continuous_coefficients.comp (continuous_id.mul hc)
    have he : b x₀ = coefficients (N δ) := by
      rw [← hy]; exact coeff_eq (norm_twist _ _ _)
    rw [← he]; exact h.tendsto _
  have ht' : Tendsto (t ∘ b) (𝓝 x₀) (𝓝 1) := by
    rw [← h1]; exact ht.self_of_nhds.1.tendsto.comp hb
  obtain ⟨g, hg, hg'⟩ := near_twisted hc hδ ha ht' hd (by
    filter_upwards [hb.eventually ht] with x hx
    exact ⟨hx.2.1, hx.2.2.2, hx.2.2.1.trans (coeff_eq (norm_twist y x σ))⟩)
  obtain ⟨V, ho, hV⟩ := isOpen_induced_iff.mp hW
  have hv : N δ ∈ V := show (⟨N δ, ha⟩ : U) ∈ Subtype.val ⁻¹' V by rw [hV]; exact hWa
  have hr : Tendsto (fun x => N δ * t (b x) ^ 2) (𝓝 x₀) (𝓝 (N δ)) := by
    simpa only [one_pow, mul_one] using! (tendsto_const_nhds (x := N δ)).mul (ht'.pow 2)
  have hk : Tendsto (fun x => y * g x * y⁻¹) (𝓝 x₀) (𝓝 1) := by
    simpa only [mul_one, mul_inv_cancel] using
      ((tendsto_const_nhds (x := y)).mul hg).mul (tendsto_const_nhds (x := y⁻¹))
  filter_upwards [hr.eventually (ho.mem_nhds hv), hk.eventually (K.isOpen.mem_nhds K.one_mem),
    hg', hb.eventually ht] with x hrx hkx hx htx
  obtain ⟨htx', he⟩ := hx
  let r : U := ⟨N δ * t (b x) ^ 2, σ.unitary.mul_mem ha (σ.unitary.pow_mem htx' 2)⟩
  have hrW : r ∈ W := by rw [← hV]; exact hrx
  have he' : twistedConj θ (g x) (δ * t (b x)) = twistedConj θ y x := he
  refine ⟨⟨r, hrW, ?_⟩, y * g x * y⁻¹, hkx, ?_⟩
  · have hh := (norm_twist y x σ).trans
      (he' ▸ (norm_twist (g x) (δ * t (b x)) σ).symm)
    rw [norm_mul ha hδ htx.2.1 htx'] at hh
    exact hh
  · change twistedConj θ _ (twistedConj θ y⁻¹ (δ * t (b x))) = _
    rw [twistedConj_mul, ← mul_assoc, inv_mul_cancel_left, ← twistedConj_mul, he',
      twistedConj_mul, mul_inv_cancel, twistedConj_one]

include hc in
/-- Local association at a twisted element whose regular norm has a unitary conjugate. -/
theorem association_of_unitary_conjugate [T2Space (GeneralLinear n E)]
    [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (μG : Measure G) [μG.IsHaarMeasure] (μU : Measure U) [μU.IsHaarMeasure]
    (x₀ y : G) (hx : IsRegularSemisimple (N x₀)) (hy : y⁻¹ * N x₀ * y ∈ σ.unitary) :
    ∃ V : Set G, IsOpen V ∧ x₀ ∈ V ∧ ∀ φ : SchwartzBruhat G,
      Function.support (φ : G → ℂ) ⊆ V → ∃ f : SchwartzBruhat U, IsAssociated σ μG μU φ f := by
  let d := twistedConj θ y x₀
  have hd : IsRegularSemisimple (N d) := by
    rw [isRegularSemisimple_iff_separable_coefficients, ← coeff_eq (norm_twist y x₀ σ)]
    exact (isRegularSemisimple_iff_separable_coefficients _).mp hx
  have hdU : N d ∈ σ.unitary := by unfold d; rwa [σ.twistedNorm_twistedConj]
  obtain ⟨t, h1, ht⟩ := perturb hd
  have hclosed : IsClosed (σ.unitary : Set G) := isClosed_eq continuous_id hc
  let : LocallyCompactSpace U := hclosed.locallyCompactSpace
  obtain ⟨K, hK, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 univ univ_mem
  let f : U →* G := (MulAut.conj y).toMonoidHom.comp σ.unitary.subtype
  have hf : Continuous f := (continuous_const.mul continuous_subtype_val).mul continuous_const
  let L := OpenSubgroup.comap f hf K
  have hL : IsCompact (L : Set U) := by
    let e := (Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)
    exact (e.isClosedEmbedding.comp hclosed.isClosedEmbedding_subtypeVal).isCompact_preimage hK
  obtain ⟨W, hWo, hWc, hWa, hWL, hs⟩ := unitary_window hc hd hdU h1 ht y hL
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp (twisted_window hc hd hdU h1 ht y x₀ rfl K hWo hWa)
  refine ⟨V, ho, hxV, fun φ hφ => ?_⟩
  exact transfer hc hK hL y (fun _ => Iff.rfl) (fun b => twistedConj θ y⁻¹ (d * t b))
    hWo hWc hWL hs φ (fun x hx' => hV (hφ hx'))

end Langlands.Shimura.ClozelPadicPlace.RegularSlice
