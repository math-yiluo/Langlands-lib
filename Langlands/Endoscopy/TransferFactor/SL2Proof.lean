import Langlands.Endoscopy.TransferFactor.SL2
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof

/-! # Evaluation of the ordinary transfer factor on the elliptic torus of SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Matrix.SpecialLinearGroup Langlands.LocalClassField Multiplicative
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.EllipticSL2

namespace Langlands.Endoscopy.TransferFactor
namespace SL2

variable {F : Type} [Field F] {d : F} [Fact (¬ IsSquare d)]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {C : Choice d W} {χ : (Extension d)ˣ →* ℂˣ} {s : Fˣ}

private theorem descend_map (x : F) :
    descend (F := F) (algebraMap F (Extension d) x) = x := by
  have h : ∃ y : F, algebraMap F (Extension d) y = algebraMap F (Extension d) x := ⟨x, rfl⟩
  rw [descend, dite_eq_left h]
  exact (algebraMap F (Extension d)).injective h.choose_spec

section RootTerms

variable [CharZero F]

private theorem splitting (hc : IsChoice C χ s) (t : Fˣ) :
    splittingSign C t = normWeight d (4 * d * ((s : F) * t)) := by
  have hu : (ω : Extension d) ^ 2 = algebraMap F (Extension d) d :=
    eval_omega_sq (AlgHom.id F (Extension d))
  unfold splittingSign
  dsimp only
  erw [splittingTerm_eq]
  change normWeight d (descend ((C.a 2 : Extension d) * algebraMap F (Extension d) (t : F) *
    (2 * ω))) = _
  have e : (C.a 2 : Extension d) * algebraMap F (Extension d) (t : F) * (2 * ω) =
      algebraMap F (Extension d) (4 * d * ((s : F) * t)) := by
    rw [hc.a_eq, map_mul, map_mul, map_mul, map_ofNat, ← hu]
    ring
  rw [e, descend_map]

omit [CharZero F] in
private theorem rootTwo (z : Torus d) : rootValue (point z) 2 = z.val.val ^ 2 := by
  norm_num [rootValue, point, zpowersHom_apply]

private theorem rootTerm (hc : IsChoice C χ s) {z : Torus d} (hz : z.val.val.im ≠ 0) :
    deltaII C.ρ roots ∅ C.a C.chi (point z) = (EllipticSL2.deltaII χ s z hz : ℂ) := by
  classical
  have e : Quotient.mk (orbitSetoid C.ρ) (-2) = Quotient.mk (orbitSetoid C.ρ) 2 :=
    Quotient.sound hc.symmetric
  have hO : orbits C.ρ roots = {Quotient.mk (orbitSetoid C.ρ) 2} := by
    simp [orbits, roots, e]
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  rw [deltaII_eq_prod_of_representatives hc.aData hc.chiData (hc.rational z) (fun _ => 2)
    (by intro O h; rw [Finset.sdiff_empty, hO, Finset.mem_singleton] at h; exact ⟨by simp [roots], h.symm⟩),
    Finset.sdiff_empty, hO, Finset.prod_singleton]
  have ea : rootArgument C.a (point z) 2 = rootRatio s z := by
    rw [rootArgument, rootTwo, hc.a_eq, rootRatio]
  rw [ea, chiValue, dite_eq_right (rootRatio_ne_zero s hz), hc.chi_eq]
  rfl

private theorem discriminant (v : AbsoluteValue F ℝ) {z : Torus d} {δ : SL(2, F)}
    (hz : Matches z δ) : (deltaIV v roots ∅ (point z) : ℂ) = rootFactor v δ := by
  have hi : z.val.val * star z.val.val = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, EllipticSL2.norm_one, map_one]
  have hm : rootValue (point z) (-2) = star z.val.val ^ 2 := by
    rw [← torus_inv_val]
    change rootValue (point z) (-2) = ((↑z.val⁻¹ : Extension d) ^ 2)
    norm_num [rootValue, point, zpowersHom_apply, zpow_neg, inv_pow]
  have hprod : (∏ α ∈ roots, (rootValue (point z) α - 1)) =
      algebraMap F (Extension d) (-(δ.val.trace ^ 2 - 4)) := by
    rw [roots, Finset.prod_insert (by norm_num), Finset.prod_singleton, rootTwo, hm,
      map_neg, hz.trace_sq_sub_four, ← eigenvalue_difference_sq]
    linear_combination (z.val.val * star z.val.val - 1) * hi
  rw [deltaIV, weylDiscriminant, weylDiscriminant, hprod, descend_map, v.map_neg,
    Finset.prod_empty, ← map_one (algebraMap F (Extension d)), descend_map,
    v.map_one, Real.sqrt_one, div_one, rootFactor]

end RootTerms

section Embeddings

variable {grp : Subgroup (ComplexGL 3 × W)}

private theorem reflection_one (P : RootPairing Bool ℤ ℤ ℤ) (i : Bool) :
    P.coreflection i 1 = -1 := by
  have hn : P.coroot i ≠ 0 := by
    intro e
    have h := P.root_coroot_two i
    rw [e, map_zero] at h
    norm_num at h
  apply mul_left_cancel₀ hn
  calc P.coroot i * P.coreflection i 1 = P.coreflection i (P.coroot i • (1 : ℤ)) := by
        rw [map_smul, smul_eq_mul]
    _ = P.coroot i * -1 := by rw [smul_eq_mul, mul_one, P.coreflection_apply_self, mul_neg_one]

private theorem tits_kernel (hc : IsChoice C χ s) (hj : Function.Injective j)
    {w : W} (hw : C.q w = 1) {r : C.P.weylGroup} {m : ComplexGL 3}
    (h : IsGaloisWeylTwist grp C.P C.b C.ρ C.q j C.x 1 w r m) : m = 1 := by
  obtain ⟨⟨l, ms, hp, hmin, hl, hm⟩, hact⟩ := h
  cases l with
  | nil => cases hl; exact hm
  | cons i l =>
    cases l with
    | cons i' l =>
      have ei := hc.rank_one.elim i' i
      subst i'
      have hinv : (RootPairing.weylGroup.ofIdx C.P i)⁻¹ = RootPairing.weylGroup.ofIdx C.P i :=
        Subtype.ext (RootPairing.Equiv.reflection_inv C.P i)
      have hsq := inv_mul_cancel (RootPairing.weylGroup.ofIdx C.P i)
      rw [hinv] at hsq
      let tail : List Bool := l >>= fun a => pure a.val
      change ((i.val :: i.val :: tail).map (RootPairing.weylGroup.ofIdx C.P)).prod = r at hp
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, hsq,
        one_mul] at hp
      have short := hmin l hp
      simp at short
    | nil =>
      obtain ⟨m', ms', ⟨_, _, _, hconj⟩, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hl
      cases htail
      simp only [List.prod_cons, List.prod_nil, mul_one] at hm
      subst m
      let a : ℂˣ := Units.mk0 2 (by norm_num)
      let t := zpowersHom ℂˣ a
      have ht := hact t
      rw [hw, inv_one, map_one, Pi.one_apply, one_mul, inv_one, mul_one, hconj] at ht
      have he := DFunLike.congr_fun (hj ht) (ofAdd 1)
      change a ^ (C.P.coreflection i 1) = a ^ (1 : ℤ) at he
      rw [reflection_one, zpow_neg, zpow_one] at he
      have h2 := congrArg Units.val he
      rw [Units.val_inv_eq_inv_val] at h2
      norm_num [a] at h2

omit [IsTopologicalGroup W] in
private theorem endoscopic_kernel {cH : W → ComplexGL 3}
    (h : IsChiEmbedding grp C.PH C.bH C.ρ C.ρ C.q C.weilChi j xH (sectionH C) cH)
    {w : W} (hw : w ∈ C.q.ker) : cH w = 1 := by
  obtain ⟨_, Λ, S, v₀, v₁, hΛ, hemb⟩ := h
  have he : pairingRootFinset C.PH = ∅ := by simp [pairingRootFinset]
  have hΛe : Λ = ∅ := Finset.Subset.antisymm (he ▸ hΛ.subset) (Finset.empty_subset _)
  obtain ⟨r, m, ⟨⟨l, ms, _, _, hl, hm⟩, _⟩, e⟩ := hemb w
  have hme : m = 1 := by
    cases l with
    | nil => cases hl; exact hm
    | cons i _ => exact i.val.elim
  simp [e, hme, he, hΛe, chiCochain, gaugeSign, sectionH, weylHom_apply, hw]

end Embeddings

section Cochains

omit [TopologicalSpace W] [IsTopologicalGroup W] in
private theorem representative {H : Subgroup W} {A S : Set W} (h : IsRightTransversalIn H A S)
    {a t : W} (ha : a ∈ A) (ht : t ∈ S) (he : a * t⁻¹ ∈ H) : cosetRep H S a = t := by
  have hex := h.2 a ha
  rw [cosetRep, dite_eq_left hex.exists]
  exact hex.unique hex.exists.choose_spec ⟨ht, he⟩

private theorem signed (hc : IsChoice C χ s) {α : ℤ} (hα : α ∈ roots)
    (σ : Extension d ≃ₐ[F] Extension d) : C.ρ σ α = α ∨ C.ρ σ α = -α := by
  simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl
  · exact hc.sign σ
  · rcases hc.sign σ with h | h <;> simp [map_neg, h]

private theorem signed_mem (hc : IsChoice C χ s) {α : ℤ} (hα : α ∈ roots)
    (σ : Extension d ≃ₐ[F] Extension d) : C.ρ σ α ∈ roots := by
  rcases signed hc hα σ with e | e
  · rwa [e]
  · rw [e]
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hα with rfl | rfl <;> simp

private theorem all_pm (hc : IsChoice C χ s) {α : ℤ} (hα : α ∈ roots) (v : W) :
    v ∈ pmStabilizer C.q C.ρ α := signed hc hα (C.q v)

omit [IsTopologicalGroup W] in
private theorem plus_kernel {v : W} (hv : C.q v = 1) (α : ℤ) :
    v ∈ plusStabilizer C.q C.ρ α := by
  change C.ρ (C.q v) α = α
  rw [hv, map_one, Module.End.one_apply]

private theorem singleton_roots (hc : IsChoice C χ s) {Λ : Finset ℤ} {S : ℤ → Finset W}
    {v₀ v₁ : ℤ → W} (h : IsChiChoice C.q C.ρ roots Λ S v₀ v₁) :
    ∃ α ∈ Λ, Λ = {α} ∧ ∃ t ∈ S α, S α = {t} := by
  classical
  have hO := h.orbit 2 (by simp [roots])
  obtain ⟨α, hα, _⟩ := hO.exists
  refine ⟨α, hα, ?_, ?_⟩
  · apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hα, ?_⟩
    have aux : ∀ β ∈ Λ, ∃ w : W, 2 = C.ρ (C.q w) β ∨ 2 = -C.ρ (C.q w) β := by
      intro β hβ
      have hb := h.subset hβ
      simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hb
      refine ⟨1, ?_⟩
      rcases hb with rfl | rfl <;> simp
    exact fun β hβ => hO.unique ⟨hβ, aux β hβ⟩ ⟨hα, aux α hα⟩
  · have ht := (h.transversal α hα).2 1 (Set.mem_univ _)
    obtain ⟨t, htm, hte⟩ := ht.exists
    refine ⟨t, htm, Finset.eq_singleton_iff_unique_mem.mpr ⟨htm, ?_⟩⟩
    exact fun t' ht' => ht.unique ⟨ht', all_pm hc (h.subset hα) _⟩ ⟨htm, hte⟩

private theorem section_kernel (hc : IsChoice C χ s) (hχ : IsWeilChiDatum C.q C.ρ roots C.weilChi)
    {Λ : Finset ℤ} {S : ℤ → Finset W} {v₀ v₁ : ℤ → W}
    (h : IsChiChoice C.q C.ρ roots Λ S v₀ v₁) {α : ℤ} (hα : α ∈ Λ) {t : W} (ht : t ∈ S α)
    {w : W} (hw : C.q w = 1) :
    chiSection C.q C.ρ C.weilChi α (v₀ α) (v₁ α)
      (cosetCocycle (pmStabilizer C.q C.ρ α) (S α) t w) = C.weilChi (C.ρ (C.q t)⁻¹ α) w := by
  have hr := h.subset hα
  have hu : C.q (t * w * t⁻¹) = 1 := by simp [hw]
  have hv : C.q (v₀ α * (t * w * t⁻¹) * (v₀ α)⁻¹) = 1 := by simp [hu]
  have hv₀ : C.ρ (C.q (v₀ α)) α = α := h.v₀_mem α hα
  have hv₀' := hχ.galois α hr (v₀ α) _ (plus_kernel hu α)
  rw [hv₀] at hv₀'
  have hb := signed_mem hc hr (C.q t)⁻¹
  have ht' := hχ.galois _ hb t w (plus_kernel hw _)
  rw [C.ρ.self_inv_apply] at ht'
  rw [cosetCocycle, representative (h.transversal α hα) (Set.mem_univ _) ht
    (all_pm hc hr _), chiSection, cosetCocycle, representative (h.pm_transversal α hα)
    (all_pm hc hr _) (Set.mem_insert _ _) (plus_kernel hv α), hv₀', ht']

private theorem tensor_kernel (hc : IsChoice C χ s) (hχ : IsWeilChiDatum C.q C.ρ roots C.weilChi)
    (u : (Extension d)ˣ) {β : ℤ} (hb : β ∈ roots) :
    tensorPoint C.P.toLinearMap (C.weilChi β (C.lift u)) β (ofAdd 1) = χ u ^ 2 := by
  change C.weilChi β (C.lift u) ^ (C.P.toLinearMap β 1) = χ u ^ 2
  have hw : C.q (C.lift u) = 1 := hc.lift_mem u
  simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · rw [hc.weil_eq, hc.pairing]; norm_num
  · rw [hχ.neg 2 (by simp [roots]) _ (plus_kernel hw 2), hc.weil_eq, map_neg,
      LinearMap.neg_apply, hc.pairing, zpow_neg, inv_zpow, inv_inv]
    norm_num

private theorem cochain_kernel (hc : IsChoice C χ s)
    (hχ : IsWeilChiDatum C.q C.ρ (pairingRootFinset C.P) C.weilChi)
    {Λ : Finset ℤ} {S : ℤ → Finset W} {v₀ v₁ : ℤ → W}
    (h : IsChiChoice C.q C.ρ (pairingRootFinset C.P) Λ S v₀ v₁)
    (p : ℤ → Prop) (u : (Extension d)ˣ) :
    chiCochain C.q C.ρ C.P.toLinearMap (pairingRootFinset C.P) C.weilChi p Λ S v₀ v₁
      (C.lift u) (ofAdd 1) = χ u ^ 2 := by
  rw [hc.roots_eq] at hχ h ⊢
  have hw : C.q (C.lift u) = 1 := hc.lift_mem u
  have gauge : gaugeSign C.ρ C.P.toLinearMap roots p (choiceGauge C.q C.ρ Λ S) 1 = 1 := by
    classical
    unfold gaugeSign
    apply Finset.prod_eq_one
    intro β hβ
    have hf := (Finset.mem_filter.mp hβ).2
    erw [inv_one, map_one, Module.End.one_apply] at hf
    tauto
  obtain ⟨α, hα, hΛ, t, ht, hS⟩ := singleton_roots hc h
  have hsec := section_kernel hc hχ h hα ht hw
  rw [hS] at hsec
  erw [chiCochain, hw, gauge, one_mul, hΛ, Finset.prod_singleton, orbitCochain, hS,
    Finset.prod_singleton, hsec]
  exact tensor_kernel hc hχ u (signed_mem hc (h.subset hα) _)

end Cochains

private theorem comparison_kernel (hc : IsChoice C χ s) {c : W → Dual}
    (h : IsDeltaIIITwoCocycle (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.weilChi j C.x xH
      1 (sectionH C) c) (u : (Extension d)ˣ) :
    χ u ^ 2 * c (C.lift u) (ofAdd 1) = 1 := by
  obtain ⟨hs, _, cG, cH, ⟨hχ, Λ, S, v₀, v₁, hΛ, hemb⟩, hH, he⟩ := h
  have hw : C.q (C.lift u) = 1 := hc.lift_mem u
  obtain ⟨r, m, hm, hG⟩ := hemb (C.lift u)
  have hme := tits_kernel hc hs.injective hw hm
  have e := he (C.lift u)
  erw [endoscopic_kernel hH (hc.lift_mem u), hG, hme, Pi.one_apply, mul_one, mul_one,
    ← map_mul] at e
  have heq := hs.injective (e.symm.trans (map_one j).symm)
  have hev := DFunLike.congr_fun heq (ofAdd 1)
  erw [MonoidHom.mul_apply, cochain_kernel hc hχ hΛ, MonoidHom.one_apply] at hev
  rwa [mul_comm]

variable [CharZero F]

private theorem comparison (hc : IsChoice C χ s) (hχ : IsChi d χ) (hco : CocycleLaw C)
    (hb : BaseChange C) {z : Torus d} {v : ℂˣ} (h : HasValue C z v) :
    v = inverseRestriction χ z := by
  obtain ⟨_, _, _, _, c, h, rfl⟩ := h
  have he : C.pair c = inverseRestriction χ := by
    apply (hχ.comparison_iff _).mp
    intro u
    rw [hb c h (hco c h) u]
    exact comparison_kernel hc h u
  rw [he]

private theorem torus_comparison (hc : IsChoice C χ s) (hχ : IsChi d χ) (hco : CocycleLaw C)
    (hb : BaseChange C) (z : Torus d) :
    HasValue C z (inverseRestriction χ z) ∧ torusTerm C z = inverseRestriction χ z := by
  obtain ⟨_, hG, hH, hs, hp, c, h, _⟩ := hc.exists_value
  have hv : HasValue C z (C.pair c z) := ⟨hG, hH, hs, hp, c, h, rfl⟩
  refine ⟨(comparison hc hχ hco hb hv) ▸ hv, comparison hc hχ hco hb ?_⟩
  exact isDeltaIIITwoValue_deltaIIITwo (D C) C.P C.b C.PH C.bH C.ρ C.ρ C.q C.pair z
    C.weilChi j C.x xH 1 (sectionH C) ⟨_, hv⟩

private theorem product_formula (hc : IsChoice C χ s) (v : AbsoluteValue F ℝ) (t : Fˣ)
    (z : Torus d) (δ : SL(2, F)) (hθ : torusTerm C z = inverseRestriction χ z) :
    deltaZero C v t z δ =
      pinnedClassical χ (inverseRestriction χ) s t z δ * rootFactor v δ := by
  by_cases h : Matches z δ
  · rw [deltaZero, ite_eq_left h, splitting hc, rootTerm hc h.1, discriminant v h,
      hθ, pinnedClassical, dite_eq_left h]
    ring
  · rw [deltaZero, ite_eq_right h, pinnedClassical, dite_eq_right h, zero_mul]

private theorem agrees (hl : LocalClasses d) (hχ : IsChi d χ) (hc : IsChoice C χ s)
    (v : AbsoluteValue F ℝ) (L : ℂ) (hL : L ^ 2 = normWeight d (-1)) (t : Fˣ)
    (z : Torus d) (δ : SL(2, F)) (hθ : torusTerm C z = inverseRestriction χ z) :
    Agrees C v L t z δ := by
  have hprod := product_formula hc v t z δ hθ
  have hcomp := (hχ.comparison_iff (inverseRestriction χ)).mpr rfl
  have hn : L⁻¹ * deltaZero C v t z δ = normWeight d (t : F) * factor v L z δ := by
    rw [hprod, ← mul_assoc]
    exact whittakerClassical_mul_rootFactor χ _ v L hl hχ hcomp hL s t z δ
  refine ⟨hn, ?_, ?_⟩
  · intro h
    rw [hprod, pinnedClassical_eq χ _ hl hχ hcomp s t h]
  · intro h
    obtain ⟨g, hg, _⟩ := exists_ll_weight v L conjugacy hl h
    refine ⟨g, hg, fun r _ => ?_⟩
    rw [llFactor_weighted v L hl r h.1 g hg, hn]
    ring

end SL2

open SL2 in
theorem sl2Transfer : SL2TransferStatement := by
  intro F _ _ d _ W _ _ _ C χ s hl hχ hc hco hb
  have hθ := torus_comparison hc hχ hco hb
  refine ⟨hθ, fun v L hL t => ⟨splitting hc t, ?_⟩⟩
  intro z δ
  exact ⟨fun h => ⟨rootTerm hc h.1, discriminant v h⟩,
    agrees hl hχ hc v L hL t z δ (hθ z).2⟩

end Langlands.Endoscopy.TransferFactor
