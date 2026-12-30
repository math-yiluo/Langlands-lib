import Langlands.Endoscopy.Weighted.FacetGradeKernelStepIndex
import Langlands.Endoscopy.Weighted.FacetGradeKernelWeights
import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof
import Langlands.Endoscopy.Weighted.TriangularOrbitProof
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Relative indices along a separating integral direction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace Displacement

open RationalLie

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v v' : ToralPoint D ℚ}
  {c : D.X →ₗ[ℤ] ℤ} {Z X : Space C.G}
  {ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G}
  {f : C.Coordinates}

local notation "K" => SeparableClosure F
local notation "power" => Gm.powerHom (Spec (CommRingCat.of F))

private theorem project (f : C.Coordinates) (hν : C.InApartment ν c)
    (p : ℤ → Prop) [DecidablePred p] (L : Submodule F (Space C.G))
    (hL : ∀ n, p n → weightSpace ν (power n) ≤ L) (X : Space C.G) :
    ∃ Y ∈ L, (f.coords Y).1 = (if p 0 then (f.coords X).1 else 0) ∧
      ∀ a : R, (f.coords Y).2 a = (if p (c (D.datum.root a)) then (f.coords X).2 a else 0) := by
  have hX : X ∈ ⨆ n : ℤ, weightSpace ν (power n) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun U =>
    ∃ Y ∈ L, (f.coords Y).1 = (if p 0 then (f.coords U).1 else 0) ∧
      ∀ a : R, (f.coords Y).2 a = (if p (c (D.datum.root a)) then (f.coords U).2 a else 0))
      hX ?_ ?_ ?_
  · intro n U hU
    obtain ⟨h₀, ha⟩ := f.support_of_weight hν hU
    by_cases hn : p n
    · refine ⟨U, hL n hn hU, ?_, fun a => ?_⟩
      · split
        · rfl
        · exact h₀ (by rintro rfl; contradiction)
      · split
        · rfl
        · exact ha a (by intro h; exact ‹¬ p _› (h.symm ▸ hn))
    · refine ⟨0, zero_mem _, ?_, fun a => ?_⟩
      · rw [map_zero]
        split
        · exact (h₀ (by rintro rfl; contradiction)).symm
        · rfl
      · rw [map_zero]
        split
        · exact (ha a (by intro h; exact hn (h ▸ ‹p _›))).symm
        · rfl
  · exact ⟨0, zero_mem _, by simp⟩
  · rintro U V ⟨Y, hY, h₁, h₂⟩ ⟨Y', hY', h₁', h₂'⟩
    refine ⟨Y + Y', L.add_mem hY hY', ?_, fun a => ?_⟩
    · simp only [map_add, Prod.fst_add, h₁, h₁']
      split <;> simp
    · simp only [map_add, Prod.snd_add, Pi.add_apply, h₂, h₂']
      split <;> simp

private theorem weight_zero (hZ : Toral C c Z) (f : C.Coordinates) (hν : C.InApartment ν c) :
    Z ∈ weightSpace ν (power 0) := by
  have hz (a : R) : (f.coords Z).2 a = 0 := by
    apply Subtype.ext
    exact congrFun (congrArg Prod.snd (C.expand.injective ((f.spec Z).trans hZ))) a
  obtain ⟨Y, hY, hT, hR⟩ := project f hν (· = 0) (weightSpace ν (power 0))
    (by rintro _ rfl; exact le_rfl) Z
  have he : Y = Z := by
    apply f.coords_injective
    exact Prod.ext (by simpa using hT) (funext fun a => by simpa [hz] using hR a)
  exact he ▸ hY

private theorem map_id_point (u : rationalPoints C.G) : rationalPoints.map (𝟙 C.G) u = u := by
  simp [rationalPoints.map_apply]

private theorem bracket_onto (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) (f : C.Coordinates) {i : ℤ} (hi : 0 < i) {Y : Space C.G}
    (hY : Y ∈ weightSpace ν (power i)) :
    ∃ U ∈ weightSpace ν (power i), ⁅U, Z⁆ = Y := by
  by_cases hy : Y = 0
  · exact ⟨0, zero_mem _, by rw [zero_lie, hy]⟩
  have hi' : ¬ ringChar k ∣ i.natAbs := by
    simpa using hc i (weight_mem f hν hY hy) 0 (Or.inl rfl) hi.ne'
  have hiF : (i : F) ≠ 0 := by
    have hval := FixesRational.addValuation_natCast P hi'
    have hn : (i.natAbs : K) ≠ 0 := FixesRational.ne_zero_of_addValuation_eq_zero hval
    have hcast : (i.natAbs : K) = (i : K) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hi]
    rw [hcast] at hn
    intro he
    exact hn (by rw [← map_intCast (algebraMap F K), he, map_zero])
  refine ⟨-((i : F)⁻¹) • Y, Submodule.smul_mem _ _ hY, ?_⟩
  rw [smul_lie, ← lie_skew, lie_weight hZ f hν hY, ← Int.cast_smul_eq_zsmul F,
    neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hiF]

/-- The triangular orbit of the toral vector contains every translate by
positive weights. -/
private theorem lift_positive (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) (f : C.Coordinates) {Y : Space C.G} (hY : Y ∈ weightsFrom ν 1) :
    ∃ g ∈ (Dynamic.unipotent ν).rationalPoints, g • Z = Z + Y := by
  have hdiff : ∀ i : ℤ, 0 < i → ∀ y ∈ (⊤ : Submodule F (Space C.G)) ⊓
      weightsFrom (ν ≫ 𝟙 C.G) (0 + i),
      ∃ z ∈ weightSpace ν (power i),
        y - ⁅Lie.targetMapLinear (𝟙 C.G) F z, Z⁆ ∈ weightsFrom (ν ≫ 𝟙 C.G) (0 + i + 1) := by
    intro i hi y hy
    simp only [Category.comp_id, zero_add] at hy ⊢
    have le : weightsFrom ν i ≤ weightSpace ν (power i) ⊔ weightsFrom ν (i + 1) := by
      refine iSup₂_le fun n hn => ?_
      rcases hn.eq_or_lt with rfl | hlt
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le n (show i + 1 ≤ n by omega) le_rfl)
    obtain ⟨u, hu, r, hr, he⟩ := Submodule.mem_sup.mp (le hy.2)
    obtain ⟨z, hz, hez⟩ := bracket_onto hν hc hZ f hi hu
    have hid : Lie.targetMapLinear (𝟙 C.G) F z = z := by
      apply Additive.toMul.injective
      apply Subtype.ext
      exact Category.comp_id _
    refine ⟨z, hz, ?_⟩
    rw [hid, hez, ← he, add_sub_cancel_left]
    exact hr
  obtain ⟨g, hg, he⟩ := triangularOrbit F C.G C.G (𝟙 C.G) ν ⊤ Z 0
    (Submodule.mem_top) (by rw [Category.comp_id]; exact weight_zero hZ f hν)
    (fun _ _ _ => Submodule.mem_top) hdiff Y ⟨Submodule.mem_top, by simpa using hY⟩
  rw [map_id_point] at he
  exact ⟨g, hg, he⟩

private theorem height_of_unipotent {g : rationalPoints C.G}
    (hg : g ∈ (Dynamic.unipotent ν).rationalPoints) : valuationHeight C.G g = 0 := by
  refine AddMonoidHom.ext fun χ => ?_
  have he : g ≫ χ.toMul.hom.hom = 1 := by
    apply Dynamic.eq_one_of_mem_unipotent_of_mem_centralizer (ν ≫ χ.toMul)
    · exact Dynamic.unipotent_le_comap ν χ.toMul _ hg
    · rw [Dynamic.mem_centralizer, Dynamic.orbit, mul_comm, inv_mul_cancel_left]
  have hev : rationalCharacterEval χ g = 1 := by
    rw [rationalCharacterEval_apply, he, map_one]
  simp [valuationHeight, hev]

private theorem higher_support (f : C.Coordinates) (hν : C.InApartment ν c)
    {g : rationalPoints C.G} (hg : g ∈ (Dynamic.unipotent ν).rationalPoints)
    {m : ℤ} (hX : X ∈ weightSpace ν (power m)) :
    (m = 0 → (f.coords (g • X - X)).1 = 0) ∧
      ∀ a : R, c (D.datum.root a) = m → (f.coords (g • X - X)).2 a = 0 := by
  have ht := (GradedNilpotent.adjointUnipotentExpansionStatement F C.G C.G
    (𝟙 C.G) ν).1 g hg m X (by rwa [Category.comp_id])
  rw [Category.comp_id, map_id_point] at ht
  let Q := fun Y : Space C.G => (m = 0 → (f.coords Y).1 = 0) ∧
    ∀ a : R, c (D.datum.root a) = m → (f.coords Y).2 a = 0
  have h₀ : Q 0 := by simp [Q]
  have hadd (U V : Space C.G) (hU : Q U) (hV : Q V) : Q (U + V) := by
    refine ⟨fun hm => ?_, fun a ha => ?_⟩
    · simp only [map_add, Prod.fst_add, hU.1 hm, hV.1 hm, add_zero]
    · simp only [map_add, Prod.snd_add, Pi.add_apply, hU.2 a ha, hV.2 a ha, add_zero]
  unfold GradedNilpotent.weightAtLeast at ht
  refine Submodule.iSup_induction _ (motive := Q) ht (fun n U hU => ?_) h₀ hadd
  refine Submodule.iSup_induction _ (motive := Q) hU (fun hn V hV => ?_) h₀ hadd
  obtain ⟨htor, hroot⟩ := f.support_of_weight hν hV
  exact ⟨fun h => htor (by omega), fun a ha => hroot a (by omega)⟩

variable {w : Words W} {N : ℕ}

private theorem mem_of_toral (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w)
    (hr : C.Realizes t) (hv : t.Position v)
    (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) {g : rationalPoints C.G} (hg : g ∈ (Dynamic.unipotent ν).rationalPoints)
    (h : g • Z - Z ∈ f.strict v 0) :
    g ∈ f.gradeKernel (fun d => hr.leading_range d hv f) := by
  refine mem_of_increase hp hn hC hr hv (height_of_unipotent hg) (fun d U hU =>
    increase_on_weights hν (fun m X hX hXd => ?_) hU)
  obtain ⟨h₀, ha⟩ := higher_support f hν hg hX
  have hinc (s : ℚ) (hs : g • X ∈ f.lattice v s) : g • X - X ∈ f.strict v s := by
    refine strict_from_same_weight hp hn hC hr hv hν hc hZ h hX hs
      (fun hm χ => ?_) (fun a hw => ?_)
    · rw [h₀ hm]
      simp
    · rw [ha a hw]
      simp
  apply hinc
  by_contra hbad
  obtain ⟨s, hs, hmem, hnot⟩ := exists_exact f hbad
  exact hnot (by simpa only [sub_add_cancel] using
    (f.strict v s).add_mem (hinc s hmem) (strict_of_lt f hs hXd))

private theorem onto (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w)
    (hr : C.Realizes t) (hv' : t.Position v')
    (hν : C.InApartment ν c) (hc : SeparatesWeights R (ringChar k) c)
    (hZ : Toral C c Z) {δ : ℚ} (hδ : 0 < δ)
    (hstep : ∀ a : R, v' (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a))
    (Y : Space C.G) (hY : Y ∈ f.strict v' 0) :
    ∃ g ∈ f.gradeKernel (fun d => hr.leading_range d hv' f), Y - (g • Z - Z) ∈ f.strict v 0 := by
  obtain ⟨U, hu, hT, hR⟩ := project f hν (0 < ·) (weightsFrom ν 1)
    (fun n hn => le_iSup₂_of_le n (show (1 : ℤ) ≤ n by omega) le_rfl) Y
  rw [ite_eq_right (lt_irrefl _)] at hT
  obtain ⟨g, hg, he⟩ := lift_positive hν hc hZ f hu
  have he' : g • Z - Z = U := by rw [he, add_sub_cancel_left]
  refine ⟨g, mem_of_toral hp hn hC hr hv' hν hc hZ hg ?_, ?_⟩
  · rw [he']
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · simp [hT]
    · rw [hR]
      split
      · exact hY.2 a
      · simp
  · rw [he', f.mem_strict, map_sub]
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · simpa [hT] using hY.1 χ
    · rw [Prod.snd_sub, Pi.sub_apply, hR]
      split
      · simp
      next h =>
        rw [sub_zero]
        refine lt_of_le_of_lt (WithTop.coe_le_coe.mpr ?_) (hY.2 a)
        have hle : δ * c (D.datum.root a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          hδ.le (by exact_mod_cast le_of_not_gt h)
        unfold rootDepth
        linarith [hstep a]

end Displacement

open Displacement

/-- The relative index at one step equals the additive relative index. -/
theorem gradeKernelStepIndex : GradeKernelStepIndexStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v v' N hp hn hC hr hv hv' f e _ _ _ hfix c δ
    hδ hcinv hc hstep
  obtain ⟨ν, hν⟩ := hr.exists_inApartment c hcinv
  obtain ⟨Z, hZ⟩ := exists_toral hr hcinv
  exact Displacement.relIndex_eq hr hv hv' hfix (hZ.mem f v')
    (fun _ hg => toral_detects hp hn hC hr hv hv' hν hc hZ hstep (hfix hg) hg)
    (onto hp hn hC hr hv' hν hc hZ hδ hstep)

end Langlands.Endoscopy.Weighted.Facet
