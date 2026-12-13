import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.JacquetLanglands.Relation
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Category.Twist

/-! # Real twists and equivalences on the linear side of the character identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.JacquetLanglands (IsRegularSemisimple HasCharacterValue determinantNorm)

attribute [local instance] trivialCoefficientAction

/-- `ν^{n t}(g) = ν^t(gⁿ)` for a positive character `ν`. -/
theorem realPowerCharacter_natCast_mul_apply {G : Type*} [Group G] (ν : G →* NNReal ˣ) (n : ℕ)
    (t : ℝ) (g : G) :
    realPowerCharacter ν ((n : ℝ) * t) g = realPowerCharacter ν t (g ^ n) := by
  rw [map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_realPowerCharacter, coe_realPowerCharacter,
    ← Complex.ofReal_pow, mul_comm, Real.rpow_mul_natCast (NNReal.coe_nonneg _)]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The character relation is compatible with real power twists: if `π̃` lifts to `π`, then
`π̃ ν^t` lifts to `π |det|^{nt}`, because `x*` lies over `xⁿ` and `|det t|ⁿ = |det x|ⁿ` whenever
`tⁿ = xⁿ`. -/
theorem IsKPCharacterLift.realPowerTwist {hn : (n : F) ≠ 0}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε πt π) (t : ℝ) :
    IsKPCharacterLift hn K H c D ε
      (Langlands.twist (kpRealPowerCharacter (projection (K.pointwiseMul (determinantTwist H c))) t)
        πt)
      (Langlands.realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π) := by
  let _ : TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨hirrt, hgen, hirr, hπt, hπ, hval⟩ := h
  have hχ : IsOpen ((kpRealPowerCharacter (projection (K.pointwiseMul (determinantTwist H c))) t).ker :
      Set (K.pointwiseMul (determinantTwist H c)).Extension) :=
    isOpen_ker_kpRealPowerCharacter _ D.continuous_projection t
  have hν : IsOpen ((realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).ker :
      Set (GeneralLinear r F)) :=
    isOpen_ker_realPowerCharacter _ (JacquetLanglands.isOpen_determinantNorm_ker F r) _
  have hπt' : IsAdmissible (Langlands.twist
      (kpRealPowerCharacter (projection (K.pointwiseMul (determinantTwist H c))) t) πt) :=
    (Langlands.isAdmissible_twist_iff _ πt hχ).mpr hπt
  have hπ' : IsAdmissible (Langlands.realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π) :=
    (Langlands.isAdmissible_twist_iff _ π hν).mpr hπ
  refine ⟨(Langlands.isIrreducible_twist_iff _ πt).mpr hirrt, fun a v => ?_,
    (Langlands.isIrreducible_twist_iff _ π).mpr hirr, hπt', hπ', fun x hx => ?_⟩
  · change ((kpRealPowerCharacter (projection (K.pointwiseMul (determinantTwist H c))) t
      (inl (K.pointwiseMul (determinantTwist H c)) a) : ℂˣ) : ℂ) •
        πt (inl (K.pointwiseMul (determinantTwist H c)) a) v = _
    rw [kpRealPowerCharacter_coefficient (inl _) (projection _) (projection_inl _) t a,
      Units.val_one, one_smul, hgen]
  · obtain ⟨a, b, ha, hb, heq⟩ := hval x hx
    have hχx : ((kpRealPowerCharacter (projection (K.pointwiseMul (determinantTwist H c))) t
        (kpTwistedStarMap hn K H c x) : ℂˣ) : ℂ) =
        (realPowerCharacter (determinantNorm F r) t (x ^ n) : ℂ) := by
      rw [kpRealPowerCharacter, MonoidHom.comp_apply, projection_kpTwistedStarMap]
    have hχt : ∀ s : GeneralLinear r F, s ^ n = x ^ n →
        ((realPowerCharacter (determinantNorm F r) ((n : ℝ) * t) s : ℂˣ) : ℂ) =
          (realPowerCharacter (determinantNorm F r) t (x ^ n) : ℂ) := by
      intro s hs
      rw [realPowerCharacter_natCast_mul_apply, hs]
    refine ⟨(realPowerCharacter (determinantNorm F r) t (x ^ n) : ℂ) * a,
      fun s => ((realPowerCharacter (determinantNorm F r) ((n : ℝ) * t) s : ℂˣ) : ℂ) * b s,
      ?_, fun s hs => ?_, ?_⟩
    · rw [← hχx]
      exact HasCharacterValue.twist _ hχ hπt' ha
    · exact HasCharacterValue.twist _ hν hπ' (hb s hs)
    · classical
      have hsum : (∑ᶠ (s : GeneralLinear r F) (_ : s ^ n = x ^ n),
            (kpWeylDiscriminantFactor s : ℂ) *
              (((realPowerCharacter (determinantNorm F r) ((n : ℝ) * t) s : ℂˣ) : ℂ) * b s) *
              (ε.val (kpTwistedStarLiftRatio hn K H c x s) : ℂ)) =
          (realPowerCharacter (determinantNorm F r) t (x ^ n) : ℂ) *
            ∑ᶠ (s : GeneralLinear r F) (_ : s ^ n = x ^ n),
              (kpWeylDiscriminantFactor s : ℂ) * b s *
                (ε.val (kpTwistedStarLiftRatio hn K H c x s) : ℂ) := by
        rw [mul_finsum]
        refine finsum_congr fun s => ?_
        rw [finsum_eq_if, finsum_eq_if]
        split_ifs with hs
        · rw [hχt s hs]
          ring
        · rw [mul_zero]
      simp only [] at heq ⊢
      rw [hsum, mul_left_comm, heq]
      ring

theorem IsKPCharacterLift.congr_right {hn : (n : F) ≠ 0}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    {W' : Type*} [AddCommGroup W'] [Module ℂ W']
    {π' : Representation ℂ (GeneralLinear r F) W'}
    (h : IsKPCharacterLift hn K H c D ε πt π) (e : π.Equiv π') :
    IsKPCharacterLift hn K H c D ε πt π' := by
  let _ : TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨hirrt, hgen, hirr, hπt, hπ, hval⟩ := h
  have hπ' := isAdmissible_of_equiv e hπ
  refine ⟨hirrt, hgen, JacquetLanglands.isIrreducible_of_equiv e hirr, hπt, hπ', fun x hx => ?_⟩
  obtain ⟨a, b, ha, hb, heq⟩ := hval x hx
  exact ⟨a, b, ha, fun s hs => (JacquetLanglands.hasCharacterValue_iff_of_equivariant
    π hπ π' hπ' e.toLinearEquiv
    (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) s _).mp
      (hb s hs), heq⟩

end Langlands.KazhdanPatterson
