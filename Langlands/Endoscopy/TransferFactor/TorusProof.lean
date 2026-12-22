import Langlands.Endoscopy.TransferFactor.Torus
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Torus.BaseChange

/-! # The torus calculation of the ordinary transfer factor -/

noncomputable section
universe u v w y
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
namespace Langlands.Endoscopy.TransferFactor
namespace TorusCase

section Sections
variable {W : Type v} [Group W] {Γ : Type u} [Group Γ]
  {X : Type w} [AddCommGroup X] {Y : Type y} [AddCommGroup Y]
  {P : RootPairing Empty ℤ X Y} {b : P.Base}
  {q : W →* Γ} {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : Empty → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

lemma section_isChiEmbedding (h : ∀ w t, s w * j t * (s w)⁻¹ = j (dualAct q ρY w t))
    (χ : X → W → ℂˣ) : IsChiEmbedding grp P b ρX ρY q χ j x s s := by
  have he : pairingRootFinset P = ∅ := by simp [pairingRootFinset]
  refine ⟨?_, ∅, fun _ => ∅, fun _ => 1, fun _ => 1, ?_, ?_⟩
  · rw [he]
    constructor <;> simp
  · rw [he]
    constructor <;> simp
  · intro w
    refine ⟨1, 1, ⟨⟨[], [], rfl, fun _ _ => Nat.zero_le _, .nil, rfl⟩, ?_⟩, ?_⟩
    · intro t
      simpa only [one_mul, inv_one, mul_one, dualAct] using h w t
    · simp [he, chiCochain, gaugeSign]

lemma chiEmbedding_eq {χ : X → W → ℂˣ} {c : W → ComplexGL n}
    (h : IsChiEmbedding grp P b ρX ρY q χ j x s c) : c = s := by
  obtain ⟨_, Λ, S, v₀, v₁, hΛ, hc⟩ := h
  have he : pairingRootFinset P = ∅ := by simp [pairingRootFinset]
  have hΛe : Λ = ∅ := Finset.Subset.antisymm (he ▸ hΛ.subset) (Finset.empty_subset _)
  funext w
  obtain ⟨ω, m, ⟨⟨l, ms, _, _, hl, hm⟩, _⟩, hw⟩ := hc w
  have hme : m = 1 := by
    cases l with
    | nil => cases hl; exact hm
    | cons i _ => exact i.val.elim
  simp [hw, hme, he, hΛe, chiCochain, gaugeSign]

variable [TopologicalSpace W] {L : TwistedMatrixLGroup W} {z : W → ComplexGL L.n}
  {D : EndoscopicDatum L z} {J : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x₀ : Empty → Multiplicative ℂ →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

lemma parameter (h₀ : IsDualSplitting L.group P b J x₀ s₀)
    (hH : IsDualSplitting D.group P b J x₀ sH)
    (hs₀ : ∀ w t, s₀ w * J t * (s₀ w)⁻¹ = J (dualAct q ρY w t))
    (hsH : ∀ w t, sH w * J t * (sH w)⁻¹ = J (dualAct q ρY w t)) :
    ∃ c : W → Multiplicative Y →* ℂˣ, (∀ w, sH w = J (c w) * s₀ w) ∧
      (∀ c', (∀ w, sH w = J (c' w) * s₀ w) → c' = c) ∧ IsDualCocycle q ρY c := by
  have hr (w : W) : sH w * (s₀ w)⁻¹ ∈ J.range := by
    apply h₀.centralizer_le
    · have hw := L.group.mul_mem (D.le (hH.section_mem w)) (L.group.inv_mem (h₀.section_mem w))
      simpa only [Prod.mk_mul_mk, Prod.inv_mk, mul_inv_cancel] using hw
    · intro t
      have hs : s₀ 1 = 1 := by simpa using (h₀.section_mul 1 1).symm
      have ht : s₀ w⁻¹ = (s₀ w)⁻¹ := inv_eq_of_mul_eq_one_right (by
        rw [← h₀.section_mul, mul_inv_cancel, hs]) |>.symm
      have hh := (hsH w (dualAct q ρY w⁻¹ t)).trans (hs₀ w (dualAct q ρY w⁻¹ t)).symm
      rw [← hs₀ w⁻¹ t, ht, inv_inv] at hh
      calc
        _ = sH w * ((s₀ w)⁻¹ * J t * s₀ w) * (sH w)⁻¹ * (sH w * (s₀ w)⁻¹) := by group
        _ = _ := by rw [hh]; group
  choose c hc using hr
  have he (w : W) : sH w = J (c w) * s₀ w := by rw [hc, inv_mul_cancel_right]
  refine ⟨c, he, ?_, ?_⟩
  · intro c' he'
    exact funext fun w => h₀.injective (mul_right_cancel ((he' w).symm.trans (he w)))
  · intro w w'
    apply h₀.injective
    rw [map_mul, ← hs₀, hc, hc, hc, hH.section_mul, h₀.section_mul]
    group

lemma deltaIIITwo_eq {T : Type*} [CommGroup T]
    (h₀ : IsDualSplitting L.group P b J x₀ s₀)
    (hH : IsDualSplitting D.group P b J x₀ sH)
    (hs₀ : ∀ w t, s₀ w * J t * (s₀ w)⁻¹ = J (dualAct q ρY w t))
    (hsH : ∀ w t, sH w * J t * (sH w)⁻¹ = J (dualAct q ρY w t))
    (hP : IsGaloisRootPairing ρX ρY P) (c : W → Multiplicative Y →* ℂˣ)
    (hc : ∀ w, sH w = J (c w) * s₀ w)
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (hpair : IsTorusPairing q ρY pair)
    (t : T) (χ : X → W → ℂˣ) :
    IsDeltaIIITwoValue D P b P b ρX ρY q pair t χ J x₀ x₀ s₀ sH (pair c t) ∧
    deltaIIITwo D P b P b ρX ρY q pair t χ J x₀ x₀ s₀ sH = pair c t := by
  have hv : IsDeltaIIITwoValue D P b P b ρX ρY q pair t χ J x₀ x₀ s₀ sH (pair c t) :=
    ⟨hP, hP, ⟨rfl, fun i => i.elim⟩, hpair, c, ⟨h₀, hH, s₀, sH,
      section_isChiEmbedding hs₀ χ, section_isChiEmbedding hsH χ, hc⟩, rfl⟩
  refine ⟨hv, ?_⟩
  obtain ⟨_, _, _, _, c', ⟨_, _, a, aH, ha, haH, he⟩, hv'⟩ :=
    isDeltaIIITwoValue_deltaIIITwo D P b P b ρX ρY q pair t χ J x₀ x₀ s₀ sH ⟨_, hv⟩
  rw [chiEmbedding_eq ha, chiEmbedding_eq haH] at he
  have hu : c' = c := funext fun w => h₀.injective (mul_right_cancel ((he w).symm.trans (hc w)))
  exact hv'.trans (by rw [hu])

end Sections

section Geometric
open scoped CategoryTheory.MonObj
variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : AlgebraicFundamentalGroup.Choice F G)

set_option backward.isDefEq.respectTransparency false in
lemma scToTorus_zero (hG : IsTorus G) : a.scToTorus = 0 := by
  have : IsCommMonObj G.X := hG.isCommMonObj
  have : Mono a.inclusion.hom.hom := a.isMaximal.2.1.mono_overHom
  have hd := a.isCover.isDerivedSubgroup.comp_eq_one (𝟙 G)
  rw [Category.comp_id] at hd
  suffices h : CommGroupScheme.groupHom a.scToTorus = 1 from congrArg Additive.ofMul h
  apply Grp.hom_ext
  apply (cancel_mono a.inclusion.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← a.scInclusion_comp, hd, Grp.comp_hom_hom,
    Grp.comp_hom_hom, Grp.Hom.hom_one, Mon.Hom.hom_one, MonObj.comp_one,
    MonObj.comp_one, Grp.Hom.hom_one, Mon.Hom.hom_one, MonObj.one_comp]

set_option backward.isDefEq.respectTransparency false in
lemma restriction_one (hG : IsTorus G) (sT : Multiplicative (a.lattice K) →* ℂˣ) :
    scRestriction F K a sT = 1 := by
  have hz : (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus = 0 := by
    rw [scToTorus_zero F a hG]
    suffices h : CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (0 : a.scTorus ⟶ a.torus)) = 1 from congrArg Additive.ofMul h
    apply Grp.hom_ext
    exact (Over.pullback (algebraBaseMap F K)).map_one (X := a.scTorus.X) (M := a.torus.X)
  apply MonoidHom.ext
  intro y
  change sT (Multiplicative.ofAdd (y.toAdd ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus)) = 1
  rw [hz, comp_zero]
  exact map_one sT

variable [IsSepClosure F K]

lemma no_roots (hG : IsTorus G) : rootSet K a.inclusion = ∅ := by
  have h : IsTorus ((GroupScheme.baseChange (algebraBaseMap F K)).obj G) := hG.baseChange
  have : IsCommMonObj ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X := h.isCommMonObj
  have hGK := a.isCover.isConnectedReductive.baseChange_fieldPoint (algebraBaseMap F K)
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := hGK.smooth
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := hGK.isAffineHom
  exact roots_eq_empty_of_isCommMonObj
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus
      a.isMaximal.1) _

omit [IsSepClosure F K] in
lemma root_factors (he : rootSet K a.inclusion = ∅)
    (γT : Lie.AffinePoints a.torus.toGrp F) (v : AbsoluteValue F ℝ)
    (aData : splitCharacters F K a.torus → Kˣ) (χ : splitCharacters F K a.torus → Kˣ → ℂˣ) :
    deltaIIOf K a.inclusion a.inclusion (𝟙 a.torus) aData χ γT = 1 ∧
    deltaIVOf K v a.inclusion a.inclusion (𝟙 a.torus) γT = 1 := by
  have hf : rootFinset K a.inclusion = ∅ := by simp [rootFinset, he]
  have h : ∃ y : F, algebraMap F K y = 1 := ⟨1, map_one _⟩
  have hd : descend (F := F) (1 : K) = 1 := by
    rw [descend, dite_eq_left h]
    exact (algebraMap F K).injective (h.choose_spec.trans (map_one _).symm)
  simp [deltaIIOf, deltaII, orbits, deltaIVOf, weylDiscriminant, hf, hd]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma value_one (hG : IsTorus G) (sT : Multiplicative (a.lattice K) →* ℂˣ)
    {κ : fixedDual (torusAction F K a.scTorus)} (hk : κ.val = scRestriction F K a sT)
    {c : TorusH1 F K a.scTorus} {v : ℂˣ} (hv : HasTorusValue F K a.scTorus κ c v) : v = 1 := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K a.scTorus a.scPreimage_isTorus
  have hk' : κ = 1 := Subtype.ext (hk.trans (restriction_one F K a hG sT))
  rw [← (he _ _ _).mpr hv, hk', map_one, map_one, MonoidHom.one_apply]

lemma cohomological_factors [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
    (hG : IsTorus G) (γT : Lie.AffinePoints a.torus.toGrp F)
    (aData : splitCharacters F K a.torus → Kˣ) (d : GaloisPinningData F K a.cover)
    (sT : Multiplicative (a.lattice K) →* ℂˣ) :
    deltaI F K a d aData sT = 1 ∧ deltaIIIOne F K a (torusPoints F F a γT) γT sT = 1 := by
  constructor
  · unfold deltaI
    split
    · rename_i h
      obtain ⟨_, _, _, _, _, _, _, hk, hv⟩ := h.choose_spec
      exact value_one F K a hG sT hk hv
    · rfl
  · unfold deltaIIIOne
    split
    · rename_i h
      obtain ⟨_, _, _, hk, hv⟩ := h.choose_spec
      exact inv_eq_one.mp (value_one F K a hG sT hk hv)
    · rfl

end Geometric

lemma pairingProduct_one {Γ Y : Type u} [Group Γ] [AddCommGroup Y] (ρ : Representation ℤ Γ Y)
    (value : ℂˣ) : PairingProduct ρ 1 1 value 1 value := by
  intro κ hk eI eIII
  have he : κ = 1 := Subtype.ext hk
  simp [he]

end TorusCase

open scoped CategoryTheory.MonObj in
open TorusCase in
set_option maxHeartbeats 1200000 in
theorem torusTransfer : TorusTransferStatement.{u,v} := by
  intro F K _ _ _ _ G _ a hG W _ _ L z D q j s₀ sH P b x ρX ρY h₀ hH hs₀ hsH
  have hP : IsGaloisRootPairing ρX ρY P :=
    ⟨latticePairing_galoisRepresentation F K a.torus, fun _ i => i.elim⟩
  have he := no_roots F K a hG
  have hr := restriction_one F K a hG
  obtain ⟨c, hc, hu, hz⟩ := parameter h₀ hH hs₀ hsH
  refine ⟨he, hr, c, hc, hu, hz, ?_⟩
  intro pair hpair γT vF aData χ χW dII dIII₂ dIV
  obtain ⟨hII, hIV⟩ := root_factors F K a he γT vF aData χ
  obtain ⟨hv, hIII₂⟩ := deltaIIITwo_eq h₀ hH hs₀ hsH hP c hc pair hpair γT χW
  refine ⟨hII, hIV, hv, hIII₂, ?_, ?_⟩
  · intro sT
    dsimp only [dII, dIII₂, dIV]
    rw [hr, hII, hIV, hIII₂]
    exact pairingProduct_one _ _
  · intro _ _ _ _ _ d sT dI dIII₁
    obtain ⟨hI, hIII₁⟩ := cohomological_factors F K a hG γT aData d sT
    refine ⟨hI, hIII₁, ?_⟩
    dsimp only [dI, dII, dIII₁, dIII₂, dIV]
    rw [hI, hII, hIII₁, hIII₂, hIV]
    simp

end Langlands.Endoscopy.TransferFactor
