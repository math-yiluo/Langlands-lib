import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension
import Langlands.Representation.Archimedean.RealSmoothIntertwinerWordExtension
import Langlands.Representation.Archimedean.RealPrincipalSeriesWordFromDirac
import Langlands.Global.RankinSelberg.RealStandardCompactDiracProof
import Langlands.Global.RankinSelberg.RealStandardCompactFinite
import Langlands.Representation.Archimedean.RealStrictCharacterLanglandsQuotient

/-!
# The Banach extension property of real principal series

The minimal principal series of `GL_n(ℝ)` attached to a list of `n` real characters has the
Banach extension property `PrincipalSeriesBanachExtension`; for `n = 0` the property holds for
every `F`. See the paired Markdown.
-/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open Langlands.Archimedean.RealStrictCharacterLanglandsQuotient
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uE

namespace Langlands.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension

/-! ### Rank zero -/

section Zero

variable {F : Type} [RCLike F]

instance subsingleton_generalLinear_zero : Subsingleton (Langlands.GeneralLinear 0 F) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩

theorem mem_kFiniteVectors_zero (f : Langlands.GeneralLinear 0 F → ℂ) :
    f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 0 F))
      (unitaryCompact F 0) := by
  rw [mem_kFiniteVectors_iff]
  have : Finite (unitaryCompact F 0) := Finite.of_subsingleton
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- For `n = 0` every function is `K`-finite and the group is trivial. -/
theorem principalSeriesBanachExtension_zero (χ : ℕ → Fˣ → ℂ) :
    PrincipalSeriesBanachExtension.{uE} F 0 χ := by
  intro E _ _ _ R _ f _
  let V := principalSeries F 0 χ
  let incl : V →ₗ[ℂ] kFiniteFunctions V (unitaryCompact F 0) :=
    { toFun := fun h => ⟨h.val, h.property, mem_kFiniteVectors_zero _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : V →ₗ[ℂ] E :=
    (DerivativeSmoothVectors.derivativeCLM (matrixModel F 0) R []).toLinearMap ∘ₗ f ∘ₗ incl
  have hT (w : kFiniteFunctions V (unitaryCompact F 0)) :
      T ⟨w, w.2.1⟩ = DerivativeSmoothVectors.derivativeCLM (matrixModel F 0) R [] (f w) := rfl
  have hG (g : Langlands.GeneralLinear 0 F) (h h' : V)
      (hh' : (h' : Langlands.GeneralLinear 0 F → ℂ) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 0 F) g h) :
      T h' = R g (T h) := by
    have hg : g = 1 := Subsingleton.elim _ _
    subst hg
    have hh : h' = h := Subtype.ext (by rw [hh', map_one]; rfl)
    rw [hh, map_one]
    rfl
  have heval (h : V) (B : ℝ)
      (hB : ∀ Xs ∈ ({[]} : Finset (List (Matrix (Fin 0) (Fin 0) F))),
        ∀ k ∈ unitaryCompact F 0,
          ‖iteratedRightDerivative F Xs (h : Langlands.GeneralLinear 0 F → ℂ) k‖ ≤ B) :
      ‖(h : Langlands.GeneralLinear 0 F → ℂ) 1‖ ≤ B :=
    hB [] (Finset.mem_singleton_self _) 1 (unitaryCompact F 0).one_mem
  by_cases hex : ∃ h₀ : V, (h₀ : Langlands.GeneralLinear 0 F → ℂ) 1 ≠ 0
  · obtain ⟨h₀, hh₀⟩ := hex
    refine ⟨T, {[]}, ‖T h₀‖ / ‖(h₀ : Langlands.GeneralLinear 0 F → ℂ) 1‖, hT, hG,
      fun h B hB => ?_⟩
    have hdecomp : h = ((h : Langlands.GeneralLinear 0 F → ℂ) 1 /
        (h₀ : Langlands.GeneralLinear 0 F → ℂ) 1) • h₀ := by
      apply Subtype.ext
      funext x
      have hx : x = 1 := Subsingleton.elim _ _
      subst hx
      change (h : Langlands.GeneralLinear 0 F → ℂ) 1 =
        ((h : Langlands.GeneralLinear 0 F → ℂ) 1 / (h₀ : Langlands.GeneralLinear 0 F → ℂ) 1) *
          (h₀ : Langlands.GeneralLinear 0 F → ℂ) 1
      field_simp
    have h1 := heval h B hB
    have hpos : 0 < ‖(h₀ : Langlands.GeneralLinear 0 F → ℂ) 1‖ := norm_pos_iff.mpr hh₀
    rw [hdecomp, map_smul, norm_smul, norm_div]
    calc
      _ = ‖T h₀‖ / ‖(h₀ : Langlands.GeneralLinear 0 F → ℂ) 1‖ *
          ‖(h : Langlands.GeneralLinear 0 F → ℂ) 1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg (norm_nonneg _) hpos.le)
  · push Not at hex
    refine ⟨T, {[]}, 0, hT, hG, fun h B _ => ?_⟩
    have hh : h = 0 := Subtype.ext (funext fun x => by
      have hx : x = 1 := Subsingleton.elim _ _
      subst hx
      exact hex h)
    rw [hh, map_zero, norm_zero, zero_mul]

end Zero

/-! ### Standard modules of characters as principal series -/

section Transport

variable {n : ℕ}

theorem isCharacterList_map_character (cs : List RealCharacterData) :
    IsCharacterList (cs.map RealBlock.character) := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨c, rfl⟩

/-- The `K`-finite functions of the real standard module of a list of characters are those of
the corresponding minimal principal series; this is the identity on functions. -/
def kFiniteStandardEquiv (cs : List RealCharacterData) :
    kFiniteFunctions (realStandardModule n (cs.map RealBlock.character)) (unitaryCompact ℝ n) ≃ₗ[ℂ]
      kFiniteFunctions (principalSeries ℝ n (realPositionCharacter (cs.map RealBlock.character)))
        (unitaryCompact ℝ n) :=
  LinearEquiv.ofEq _ _ (by rw [realStandardModule_eq (isCharacterList_map_character cs)])

theorem kFiniteStandardEquiv_apply_coe (cs : List RealCharacterData)
    (w : kFiniteFunctions (realStandardModule n (cs.map RealBlock.character))
      (unitaryCompact ℝ n)) :
    ((kFiniteStandardEquiv cs w : Langlands.GeneralLinear n ℝ → ℂ)) =
      (w : Langlands.GeneralLinear n ℝ → ℂ) :=
  rfl

theorem kFiniteStandardEquiv_realStandardRep (cs : List RealCharacterData)
    (k : Matrix.unitaryGroup (Fin n) ℝ)
    (w : kFiniteFunctions (realStandardModule n (cs.map RealBlock.character))
      (unitaryCompact ℝ n)) :
    kFiniteStandardEquiv cs (realStandardRep n (cs.map RealBlock.character) k w) =
      principalSeriesRep ℝ n (realPositionCharacter (cs.map RealBlock.character)) k
        (kFiniteStandardEquiv cs w) :=
  Subtype.ext rfl

theorem kFiniteStandardEquiv_realStandardLie (cs : List RealCharacterData)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (w : kFiniteFunctions (realStandardModule n (cs.map RealBlock.character))
      (unitaryCompact ℝ n)) :
    kFiniteStandardEquiv cs (realStandardLie n (cs.map RealBlock.character) (1 ⊗ₜ X) w) =
      principalSeriesLie ℝ n (realPositionCharacter (cs.map RealBlock.character)) (1 ⊗ₜ X)
        (kFiniteStandardEquiv cs w) := by
  apply Subtype.ext
  rw [kFiniteStandardEquiv, LinearEquiv.coe_ofEq_apply, realStandardLie,
    kFiniteLie_one_tmul_apply_coe, principalSeriesLie, kFiniteLie_one_tmul_apply_coe]
  rfl

end Transport

/-! ### Real principal series -/

section Real

variable {r : ℕ}

local notation "G" => Langlands.GeneralLinear (r + 1) ℝ
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ
local notation "I" => matrixModel ℝ (r + 1)
local notation "R₀" ds:max => RealStandardCompactBanach.representation (n := r + 1) ds

/- The ambient submodule norm on the compact Banach carrier, supplied directly so that instance
search does not explore the C⋆-algebra structures of the ambient continuous functions. -/
private local instance carrierNormedAddCommGroup (m : ℕ) (ds : List RealBlock) :
    NormedAddCommGroup (RealStandardCompactBanach.Carrier m ds) :=
  (RealStandardCompactBanach.closureSubmodule (n := m) ds).normedAddCommGroup

private local instance carrierNormedSpace (m : ℕ) (ds : List RealBlock) :
    NormedSpace ℂ (RealStandardCompactBanach.Carrier m ds) :=
  (RealStandardCompactBanach.closureSubmodule (n := m) ds).normedSpace

theorem seminorm_finsetSum_apply {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*}
    (s : Finset ι) (p : ι → Seminorm ℂ E) (x : E) :
    (∑ i ∈ s, p i) x = ∑ i ∈ s, p i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Iterated Banach Lie derivatives of a compact restriction are compact restrictions of
iterated right derivatives. -/
theorem iteratedLieDerivative_embed (ds : List RealBlock) :
    ∀ (Xs : List M) (f : realStandardModule (r + 1) ds),
      ∃ f' : realStandardModule (r + 1) ds,
        (f' : G → ℂ) = iteratedRightDerivative ℝ Xs (f : G → ℂ) ∧
        iteratedLieDerivative I (R₀ ds) Xs (RealStandardCompactBanach.embed ds f) =
          RealStandardCompactBanach.embed ds f'
  | [], f => ⟨f, rfl, rfl⟩
  | X :: Xs, f => by
    obtain ⟨f', hf', h⟩ := iteratedLieDerivative_embed ds Xs f
    refine ⟨RealStandardCompactBanach.differentiate ds X f', ?_, ?_⟩
    · rw [RealStandardCompactBanach.differentiate_val, hf']
      rfl
    · change lieDerivative I (R₀ ds) X (iteratedLieDerivative I (R₀ ds) Xs _) = _
      rw [h, RealStandardCompactBanach.lieDerivative_embed]

theorem norm_embed_le (ds : List RealBlock) (f : realStandardModule (r + 1) ds) {B : ℝ}
    (hB : ∀ k ∈ unitaryCompact ℝ (r + 1), ‖(f : G → ℂ) k‖ ≤ B) :
    ‖RealStandardCompactBanach.embed ds f‖ ≤ B := by
  change ‖RealStandardCompactBanach.compactRestriction ds f‖ ≤ B
  rw [ContinuousMap.norm_le_of_nonempty]
  intro k
  rw [RealStandardCompactBanach.compactRestriction_apply]
  exact hB _ k.2

theorem derivativeCLM_nil_representation {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : G →* (E →L[ℂ] E)) (g : G) (y : DerivativeSmoothVectors I R) :
    DerivativeSmoothVectors.derivativeCLM I R []
        (DerivativeSmoothVectors.representation I R g y) =
      R g (DerivativeSmoothVectors.derivativeCLM I R [] y) := by
  rw [DerivativeSmoothVectors.derivativeCLM_apply, DerivativeSmoothVectors.derivativeCLM_apply,
    iteratedLieDerivative_nil, iteratedLieDerivative_nil,
    DerivativeSmoothVectors.toSmooth_representation]
  rfl

/-- The minimal principal series of `GL_{r+1}(ℝ)` attached to a list of `r + 1` real characters
has the Banach extension property. -/
theorem principalSeriesBanachExtension_succ (cs : List RealCharacterData)
    (hcs : cs.length = r + 1) :
    PrincipalSeriesBanachExtension.{uE} ℝ (r + 1)
      (realPositionCharacter (cs.map RealBlock.character)) := by
  intro E _ _ _ R hR f hf
  let ds := cs.map RealBlock.character
  have heq : realStandardModule (r + 1) ds = principalSeries ℝ (r + 1) (realPositionCharacter ds) :=
    realStandardModule_eq (isCharacterList_map_character cs)
  let eK := kFiniteStandardEquiv (n := r + 1) cs
  let f' := f.comp eK.toLinearMap
  have hf' : IsSmoothGKIntertwiner ℝ (r + 1) R (realStandardRep (r + 1) ds)
      (realStandardLie (r + 1) ds) f' := by
    constructor
    · intro k w
      change f (eK _) = _
      rw [kFiniteStandardEquiv_realStandardRep]
      exact hf.1 k (eK w)
    · intro X w
      change f (eK _) = _
      rw [kFiniteStandardEquiv_realStandardLie]
      exact hf.2 X (eK w)
  obtain ⟨T₀, ⟨hT₀G, hT₀f⟩, -⟩ := realPrincipalSeriesSmoothExtension_of_wordBound
    (realPrincipalSeriesWordBound_of_compactDirac.{uE}
      RealStandardCompactDirac.realStandardCompactDirac) r cs hcs R hR f' hf'
  let eS := LinearEquiv.ofEq _ _ heq.symm
  let L : DerivativeSmoothVectors I (R₀ ds) →L[ℂ] E :=
    (DerivativeSmoothVectors.derivativeCLM I R []).comp T₀
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_sum_of_continuous
    (DerivativeSmoothVectors.withSeminorms_wordSeminormFamily I (R₀ ds))
    ((normSeminorm ℂ E).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  refine ⟨L.toLinearMap ∘ₗ (RealStandardCompactBanach.derivativeEquiv ds).toLinearMap ∘ₗ
    eS.toLinearMap, s, C * s.card, ?_, ?_, ?_⟩
  · intro w
    have hw : RealStandardCompactBanach.derivativeEquiv ds (eS ⟨w, w.2.1⟩) =
        (RealStandardCompactBanach.compactFiniteEquiv (n := r + 1) ds (eK.symm w)).val := by
      rw [RealStandardCompactBanach.compactFiniteEquiv_val]
      rfl
    change DerivativeSmoothVectors.derivativeCLM I R []
      (T₀ (RealStandardCompactBanach.derivativeEquiv ds (eS ⟨w, w.2.1⟩))) = _
    rw [hw, hT₀f]
    change DerivativeSmoothVectors.derivativeCLM I R [] (f (eK (eK.symm w))) = _
    rw [LinearEquiv.apply_symm_apply]
  · intro g h h' hh'
    have hS : eS h' = RealStandardCompactBanach.translate ds g (eS h) := by
      apply Subtype.ext
      change (h' : G → ℂ) = _
      rw [hh']
      rfl
    change DerivativeSmoothVectors.derivativeCLM I R []
        (T₀ (RealStandardCompactBanach.derivativeEquiv ds (eS h'))) =
      R g (DerivativeSmoothVectors.derivativeCLM I R []
        (T₀ (RealStandardCompactBanach.derivativeEquiv ds (eS h))))
    rw [hS, RealStandardCompactBanach.derivativeEquiv_translate, hT₀G,
      derivativeCLM_nil_representation]
  · intro h B hB
    let x := RealStandardCompactBanach.derivativeEquiv ds (eS h)
    have hx := hC x
    rw [Seminorm.comp_apply, coe_normSeminorm] at hx
    have hterm : ∀ Xs ∈ s, DerivativeSmoothVectors.wordSeminormFamily I (R₀ ds) Xs x ≤ B := by
      intro Xs hXs
      rw [DerivativeSmoothVectors.wordSeminormFamily_apply]
      have hxv : (DerivativeSmoothVectors.toSmooth I (R₀ ds) x).val =
          RealStandardCompactBanach.embed ds (eS h) :=
        RealStandardCompactBanach.toSmooth_derivativeEquiv ds (eS h)
      obtain ⟨f', hf'v, hf'⟩ := iteratedLieDerivative_embed ds Xs (eS h)
      rw [hxv, hf']
      apply norm_embed_le
      intro k hk
      rw [hf'v]
      exact hB Xs hXs k hk
    have hsum : (∑ Xs ∈ s, DerivativeSmoothVectors.wordSeminormFamily I (R₀ ds) Xs) x ≤
        s.card * B := by
      rw [seminorm_finsetSum_apply]
      have := Finset.sum_le_card_nsmul s
        (fun Xs => DerivativeSmoothVectors.wordSeminormFamily I (R₀ ds) Xs x) B hterm
      simpa [nsmul_eq_mul] using this
    change ‖L x‖ ≤ (C : ℝ) * s.card * B
    calc
      ‖L x‖ ≤ (C • ∑ Xs ∈ s, DerivativeSmoothVectors.wordSeminormFamily I (R₀ ds) Xs) x := hx
      _ = (C : ℝ) * (∑ Xs ∈ s, DerivativeSmoothVectors.wordSeminormFamily I (R₀ ds) Xs) x := by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      _ ≤ (C : ℝ) * (s.card * B) := mul_le_mul_of_nonneg_left hsum C.2
      _ = _ := by ring

end Real

end Langlands.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension
