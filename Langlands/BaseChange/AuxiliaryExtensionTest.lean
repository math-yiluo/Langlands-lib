import Langlands.BaseChange.AuxiliaryExtensionCharacter
import Langlands.BaseChange.AuxiliaryGroupTest
import Langlands.BaseChange.AuxiliaryTransferUnit

/-!
# The auxiliary test on `GL_m(E)` before the Galois sum

Let `φ = Λ_G · 1_{ζ_G Fˣ K_a(F)}` be the auxiliary test on `GL_{md}(F)` (`testFun`) with
`ζ_G = ι(ζ_H)` the restriction of `ζ_H ∈ GL_m(O_E)`. The function `f₁ = C · Δ · (φ ∘ ι)` on
`GL_m(E)`, with `Δ` the transfer factor, is supported on `ι⁻¹(ζ_G Fˣ K_a(F)) = ζ_H Fˣ K_a(E)`.
If a character `Λ_H` of the inducing group `J_H` of `GL_m(E)` satisfies
`Λ_H(c) = Λ_G(c) κ(c)^K` on the scalars `c ∈ Fˣ` (with `K` the exponent of the scalar rule of
`Δ`) and `Λ_H(k) = Λ_G(ι k)` on `K_a(E)`, then `f₁ = Λ_H · F` on `J_H` for a function `F` of
the cosets of `M'_H = Fˣ K_a(E)`, supported at the coset of `ζ_H`. Consequently `f₁` is a finite
linear combination of supercuspidal coefficients of `GL_m(E)` and is locally constant. This
is the test `f₁` of the construction used here, which follows Henniart–Herb, *Automorphic
induction for GL(n)*, Appendix A.1–A.2 (printed pp. 185–186), with the scalar support window
described in `AuxiliaryGroupTest`.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko Langlands.BaseChange.AuxiliaryTransfer
open scoped Classical Pointwise

namespace Langlands.BaseChange.ResidueRigidity

universe u v

section CosetFun

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A function `g ↦ Λ(g) f(g M')` on an open subgroup `J`, extended by zero, is locally
constant when `Λ` has open kernel and `M'` is open. -/
theorem isLocallyConstant_cosetFun (J : Subgroup G) (hJ : IsOpen (J : Set G))
    (M' : Subgroup J) (hM : IsOpen (M' : Set J)) (Λ : J →* ℂˣ)
    (hΛ : IsOpen ((Λ.ker : Subgroup J) : Set J)) (f : J ⧸ M' → ℂ) :
    IsLocallyConstant (fun g : G => if hg : g ∈ J then
      ((Λ ⟨g, hg⟩ : ℂˣ) : ℂ) * f (QuotientGroup.mk (⟨g, hg⟩ : J)) else 0) := by
  set U : Subgroup G := (Λ.ker ⊓ M').map J.subtype
  have hU : IsOpen (U : Set G) := hJ.isOpenMap_subtype_val _ (hΛ.inter hM)
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨x • (U : Set G), hU.leftCoset x, ⟨1, U.one_mem, mul_one x⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨w', ⟨hw'Λ, hw'M⟩, rfl⟩ := Subgroup.mem_map.1 hw
  simp only [smul_eq_mul, Subgroup.coe_subtype]
  by_cases hx : x ∈ J
  · have hc : x * (w' : G) ∈ J := J.mul_mem hx w'.2
    simp only [hc, hx, ↓reduceDIte]
    have h1 : (⟨x * w', hc⟩ : J) = ⟨x, hx⟩ * w' := rfl
    have h2 : (QuotientGroup.mk (⟨x, hx⟩ * w' : J) : J ⧸ M') = QuotientGroup.mk (⟨x, hx⟩ : J) := by
      rw [QuotientGroup.eq]
      have : (⟨x, hx⟩ * w' : J)⁻¹ * ⟨x, hx⟩ = w'⁻¹ := by group
      rw [this]
      exact M'.inv_mem hw'M
    rw [h1, h2, map_mul, MonoidHom.mem_ker.1 hw'Λ, mul_one]
  · have hc : x * (w' : G) ∉ J := by
      intro h
      apply hx
      have : x = x * w' * (w' : G)⁻¹ := by group
      rw [this]
      exact J.mul_mem h (J.inv_mem w'.2)
    simp only [hc, hx, ↓reduceDIte]

end CosetFun

section ScalarLevel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

/-- The subgroup `Z K_a` of the inducing group, for a subgroup `Z` of `Kˣ` (acting by
scalars). -/
abbrev scalarLevelSub (Z : Subgroup Kˣ) (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (a : ℕ) : Subgroup (inducingGroup ζ hϖ a) :=
  (subScalarMul Z (principalCongruence (n := Fin N) hϖ a :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) K))).subgroupOf (inducingGroup ζ hϖ a)

theorem principalCongruence_mem_scalarLevelSub (Z : Subgroup Kˣ)
    (ζ : Matrix (Fin N) (Fin N) 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    (k : Matrix.GeneralLinearGroup (Fin N) K) (hk : k ∈ principalCongruence (n := Fin N) hϖ a) :
    (⟨k, principalCongruence_le_inducingGroup ζ hϖ a hk⟩ : inducingGroup ζ hϖ a) ∈
      scalarLevelSub Z ζ hϖ a := by
  rw [Subgroup.mem_subgroupOf]
  exact le_subScalarMul _ _ hk

theorem scalar_mem_scalarLevelSub (Z : Subgroup Kˣ) (ζ : Matrix (Fin N) (Fin N) 𝒪[K])
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) {z : Kˣ} (hz : z ∈ Z) :
    (⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ : inducingGroup ζ hϖ a) ∈ scalarLevelSub Z ζ hϖ a := by
  rw [Subgroup.mem_subgroupOf]
  exact scalar_mem_subScalarMul _ _ hz

theorem isOpen_scalarLevelSub (Z : Subgroup Kˣ) (ζ : Matrix (Fin N) (Fin N) 𝒪[K])
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) :
    IsOpen ((scalarLevelSub Z ζ hϖ a : Subgroup (inducingGroup ζ hϖ a)) :
      Set (inducingGroup ζ hϖ a)) :=
  Subgroup.subgroupOf_isOpen _ _ (Subgroup.isOpen_mono (le_subScalarMul _ _)
    (principalCongruence (n := Fin N) hϖ a).isOpen)

end ScalarLevel

section Extension

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] {d : ℕ} {b : Module.Basis (Fin d) F E}
  (hb : IsIntegralBasis b) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]} (hϖ' : Irreducible ϖ')
  (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)
  {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d) {m : ℕ}
  (ζ : Matrix (Fin m) (Fin m) 𝒪[E]) (hζ : IsUnit ζ) (hζG : IsUnit (hb.restrictionIntegral m ζ))
  {a : ℕ} (ha : 1 ≤ a)
  (hsep : ((hb.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F])).charpoly.Separable)
  (κ : Fˣ →* Circle) (hκu : ∀ v : Fˣ, valuation F (v : F) = 1 → κ v = 1) {e₀ : E}
  (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
  (ΛG : inducingGroup (hb.restrictionIntegral m ζ) hϖ a →* ℂˣ)
  (ΛH : inducingGroup ζ hϖ' a →* ℂˣ)
  (hscal : ∀ c : Fˣ,
    ((ΛH ⟨_, scalar_mem_inducingGroup ζ hϖ' a (Units.map (algebraMap F E).toMonoidHom c)⟩ :
      ℂˣ) : ℂ) =
      ((ΛG ⟨_, scalar_mem_inducingGroup _ hϖ a c⟩ : ℂˣ) : ℂ) *
        ((κ c : Circle) : ℂ) ^ (m * m * pairCount d))
  (hK : ∀ k (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
    ((ΛH ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩ : ℂˣ) : ℂ) =
      ((ΛG ⟨restrictionEmbedding b m k, principalCongruence_le_inducingGroup _ hϖ a
        ((restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a k).2 hk)⟩ : ℂˣ) : ℂ))
  (C : ℂ)

variable (F) in
/-- The function on the cosets of `M'_H = Fˣ K_a(E)` in `J_H` supported at the coset of `ζ_H`
with value `c₀` there. -/
def transferCosetFun (c₀ : ℂ) :
    inducingGroup ζ hϖ' a ⧸ scalarLevelSub (Units.map (algebraMap F E).toMonoidHom).range ζ hϖ' a →
      ℂ :=
  fun q => if q = QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ' a⟩ : inducingGroup ζ hϖ' a)
    then c₀ else 0

omit [FiniteDimensional F E] in
include hσ ha hsep hκu he₀ he hscal hK in
/-- **The test `f₁` as a coset function.** On `GL_m(E)`, `C · Δ · (φ ∘ ι)` equals
`h ↦ Λ_H(h) F(h M'_H)` on `J_H` (and `0` off `J_H`), where `M'_H = Fˣ K_a(E)` and `F` is
supported at the coset of `ζ_H`. -/
theorem transferTest_eq :
    (fun h => C * inductionTransferFactor b κ σ e₀ h *
        testFun (hb.restrictionIntegral m ζ) hζG hϖ a ΛG (restrictionEmbedding b m h)) =
      fun h => if hh : h ∈ inducingGroup ζ hϖ' a then ((ΛH ⟨h, hh⟩ : ℂˣ) : ℂ) *
        transferCosetFun F hϖ' ζ hζ (C * inductionTransferFactor b κ σ e₀ (zetaGL ζ hζ) *
            ((ΛG ⟨zetaGL _ hζG, zetaGL_mem _ hζG hϖ a⟩ : ℂˣ) : ℂ) *
            ((ΛH ⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ' a⟩ : ℂˣ) : ℂ)⁻¹)
          (QuotientGroup.mk (⟨h, hh⟩ : inducingGroup ζ hϖ' a)) else 0 := by
  set ι₀ : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom with hι₀
  have hfc : ∀ (c : Fˣ) (g : GeneralLinear m E), fieldScalar m c * g = g * fieldScalar m c :=
    fun c g => Matrix.GeneralLinearGroup.scalar_commute _ g
  funext h
  show C * inductionTransferFactor b κ σ e₀ h *
      testFun (hb.restrictionIntegral m ζ) hζG hϖ a ΛG (restrictionEmbedding b m h) = _
  by_cases hS : restrictionEmbedding b m h ∈ testSet (hb.restrictionIntegral m ζ) hζG hϖ a
  · obtain ⟨c, k, hk, rfl⟩ :=
      (restrictionEmbedding_mem_testSet_iff hb hϖ hϖ' hϖϖ ζ hζ hζG a h).1 hS
    obtain ⟨hgJ, hgq⟩ := hS
    have hhJ : zetaGL ζ hζ * (fieldScalar m c * k) ∈ inducingGroup ζ hϖ' a :=
      (inducingGroup ζ hϖ' a).mul_mem (zetaGL_mem ζ hζ hϖ' a)
        ((inducingGroup ζ hϖ' a).mul_mem (scalar_mem_inducingGroup ζ hϖ' a (ι₀ c))
          (principalCongruence_le_inducingGroup ζ hϖ' a hk))
    -- the transfer factor
    have hΔ : inductionTransferFactor b κ σ e₀ (zetaGL ζ hζ * (fieldScalar m c * k)) =
        ((κ c : Circle) : ℂ) ^ (m * m * pairCount d) *
          inductionTransferFactor b κ σ e₀ (zetaGL ζ hζ) := by
      rw [← mul_assoc, ← hfc c (zetaGL ζ hζ), mul_assoc,
        inductionTransferFactor_fieldScalar_mul κ e₀ b c]
      congr 1
      obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.1 hk
      obtain ⟨B, hB⟩ := exists_sub_one_eq_smul_of_mem_ker a hk₀
      have hw : zetaGL ζ hζ * integralMap k₀ = integralMap (hζ.unit * k₀) := by
        rw [map_mul]
        rfl
      rw [hw, zetaGL]
      refine inductionTransferFactor_eq_of_separable hb hσ _ _ ?_
        (by simpa only [IsUnit.unit_spec] using hsep) κ hκu he₀ he
      have h1 : ((hζ.unit * k₀ : Matrix.GeneralLinearGroup (Fin m) 𝒪[E]) :
          Matrix (Fin m) (Fin m) 𝒪[E]) = ζ * (k₀ : Matrix (Fin m) (Fin m) 𝒪[E]) := by
        rw [Units.val_mul, IsUnit.unit_spec]
      rw [h1, restrictionIntegral_mul_residue hb hϖ hϖϖ ζ ha hB]
      exact hsep
    -- the character on `GL_{md}(F)`
    have hkG := (restrictionEmbedding_mem_principalCongruence_iff hb hϖ hϖ' hϖϖ a k).2 hk
    have hsplitG : (⟨restrictionEmbedding b m (zetaGL ζ hζ * (fieldScalar m c * k)), hgJ⟩ :
        inducingGroup (hb.restrictionIntegral m ζ) hϖ a) =
        ⟨_, zetaGL_mem _ hζG hϖ a⟩ * (⟨_, scalar_mem_inducingGroup _ hϖ a c⟩ *
          ⟨_, principalCongruence_le_inducingGroup _ hϖ a hkG⟩) := by
      apply Subtype.ext
      change restrictionEmbedding b m (zetaGL ζ hζ * (fieldScalar m c * k)) =
        zetaGL _ hζG * (Matrix.GeneralLinearGroup.scalar (Fin (m * d)) c *
          restrictionEmbedding b m k)
      rw [map_mul, map_mul, restrictionEmbedding_zetaGL hb ζ hζ hζG,
        restrictionEmbedding_fieldScalar]
    have hsplitH : (⟨zetaGL ζ hζ * (fieldScalar m c * k), hhJ⟩ : inducingGroup ζ hϖ' a) =
        ⟨_, zetaGL_mem ζ hζ hϖ' a⟩ * (⟨_, scalar_mem_inducingGroup ζ hϖ' a (ι₀ c)⟩ *
          ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩) := rfl
    have hq : (QuotientGroup.mk (⟨zetaGL ζ hζ * (fieldScalar m c * k), hhJ⟩ :
        inducingGroup ζ hϖ' a) : inducingGroup ζ hϖ' a ⧸
          scalarLevelSub (Units.map (algebraMap F E).toMonoidHom).range ζ hϖ' a) =
        QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ' a⟩ : inducingGroup ζ hϖ' a) := by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have : (((⟨zetaGL ζ hζ * (fieldScalar m c * k), hhJ⟩ : inducingGroup ζ hϖ' a)⁻¹ *
          ⟨_, zetaGL_mem ζ hζ hϖ' a⟩ : inducingGroup ζ hϖ' a) : GeneralLinear m E) =
          (fieldScalar m c * k)⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [this]
      exact Subgroup.inv_mem _ ⟨ι₀ c, ⟨c, rfl⟩, k, hk, rfl⟩
    rw [testFun_of_mem _ hζG hϖ a ΛG hgJ, ite_eq_left hgq, mul_one, hΔ]
    simp only [hhJ, ↓reduceDIte, transferCosetFun]
    rw [hq, ite_eq_left rfl, hsplitG, hsplitH, map_mul, map_mul, map_mul, map_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, hscal c, hK k hk]
    have hu : ((ΛH ⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ' a⟩ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  · have h0 : testFun (hb.restrictionIntegral m ζ) hζG hϖ a ΛG (restrictionEmbedding b m h) = 0 := by
      by_contra h0
      exact hS ((testFun_ne_zero_iff _ hζG hϖ a ΛG _).1 h0)
    rw [h0, mul_zero]
    by_cases hh : h ∈ inducingGroup ζ hϖ' a
    · simp only [hh, ↓reduceDIte, transferCosetFun]
      have hq : ¬ (QuotientGroup.mk (⟨h, hh⟩ : inducingGroup ζ hϖ' a) :
          inducingGroup ζ hϖ' a ⧸
            scalarLevelSub (Units.map (algebraMap F E).toMonoidHom).range ζ hϖ' a) =
          QuotientGroup.mk (⟨zetaGL ζ hζ, zetaGL_mem ζ hζ hϖ' a⟩ : inducingGroup ζ hϖ' a) := by
        intro hq
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hq
        obtain ⟨z, ⟨c, rfl⟩, k, hk, hzk⟩ := hq
        apply hS
        refine (restrictionEmbedding_mem_testSet_iff hb hϖ hϖ' hϖϖ ζ hζ hζG a h).2
          ⟨c⁻¹, k⁻¹, Subgroup.inv_mem _ hk, ?_⟩
        change h⁻¹ * zetaGL ζ hζ = Matrix.GeneralLinearGroup.scalar (Fin m) (ι₀ c) * k at hzk
        have hinv : fieldScalar m c⁻¹ = (Matrix.GeneralLinearGroup.scalar (Fin m) (ι₀ c))⁻¹ :=
          map_inv (fieldScalar m) c
        have hcomm := Matrix.GeneralLinearGroup.scalar_commute (n := Fin m) (ι₀ c)⁻¹ k⁻¹
        rw [map_inv] at hcomm
        rw [hinv]
        calc h = zetaGL ζ hζ * (h⁻¹ * zetaGL ζ hζ)⁻¹ := by group
          _ = _ := by rw [hzk, mul_inv_rev, ← hcomm]
      rw [ite_eq_right hq, mul_zero]
    · simp only [hh, ↓reduceDIte]

omit [FiniteDimensional F E] in
include hζ hσ ha hsep hκu he₀ he hscal hK in
/-- **Local constancy** of `f₁`. -/
theorem isLocallyConstant_transferTest
    (hΛopen : IsOpen ((ΛH.ker : Subgroup (inducingGroup ζ hϖ' a)) :
      Set (inducingGroup ζ hϖ' a))) :
    IsLocallyConstant (fun h => C * inductionTransferFactor b κ σ e₀ h *
        testFun (hb.restrictionIntegral m ζ) hζG hϖ a ΛG (restrictionEmbedding b m h)) := by
  rw [transferTest_eq hb hϖ hϖ' hϖϖ hσ ζ hζ hζG ha hsep κ hκu he₀ he ΛG ΛH hscal hK C]
  exact isLocallyConstant_cosetFun _ (isOpen_inducingGroup ζ hϖ' a)
    (scalarLevelSub (Units.map (algebraMap F E).toMonoidHom).range ζ hϖ' a)
    (isOpen_scalarLevelSub _ ζ hϖ' a) ΛH hΛopen _

include hζ hσ ha hsep hκu he₀ he hscal hK in
/-- **Supercuspidal expansion** of `f₁`. -/
theorem transferTest_mem_span (hm : 0 < m) {e M : ℕ}
    (hζr : IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[E])) e M) (ψ : AddChar F Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[F] F, ψ t = 1)
    (hψO : ∃ c : 𝒪[E], traceAddChar ψ (c : E) ≠ 1) (l : Fˣ →* Circle)
    (hΛopen : IsOpen ((ΛH.ker : Subgroup (inducingGroup ζ hϖ' a)) :
      Set (inducingGroup ζ hϖ' a)))
    (hΛH : ∀ k (hk : k ∈ principalCongruence (n := Fin m) hϖ' a),
      ((ΛH ⟨k, principalCongruence_le_inducingGroup ζ hϖ' a hk⟩ : ℂˣ) : ℂ) =
        (betaChar hϖ' a (traceAddChar ψ) (hb.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ) _
          (smul_mem_powerLattice_neg ζ ϖ' ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ : ℂ) *
          (l (LocalClassField.normUnits F E (Matrix.GeneralLinearGroup.det k)) : ℂ)) :
    (fun h => C * inductionTransferFactor b κ σ e₀ h *
        testFun (hb.restrictionIntegral m ζ) hζG hϖ a ΛG (restrictionEmbedding b m h)) ∈
      Submodule.span ℂ {f | IsSupercuspidalCoefficient f} := by
  rw [transferTest_eq hb hϖ hϖ' hϖϖ hσ ζ hζ hζG ha hsep κ hκu he₀ he ΛG ΛH hscal hK C]
  refine mem_span_isSupercuspidalCoefficient hm hζr hϖ' ha (traceAddChar ψ)
    (hb.traceAddChar_eq_one hϖ hϖ' hϖϖ ψ hψ) hψO (l.comp (LocalClassField.normUnits F E)) ΛH
    hΛopen hΛH (scalarLevelSub (Units.map (algebraMap F E).toMonoidHom).range ζ hϖ' a)
    (principalCongruence_mem_scalarLevelSub _ ζ hϖ' a)
    (fun z hz => scalar_mem_scalarLevelSub _ ζ hϖ' a ?_) _
  have hne : (ϖ : F) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine ⟨Units.mk0 (ϖ : F) hne, Units.ext ?_⟩
  change algebraMap F E (ϖ : F) = (z : E)
  rw [hz, hϖϖ]

end Extension

end Langlands.BaseChange.ResidueRigidity
