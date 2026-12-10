import Langlands.Representation.Hecke.ProductLevelPowerSupport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Jacquet.SphericalCompressionNonNilpotent
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof
import Langlands.Representation.Smooth.Factorization.TwoFactorFixedVectorsProof
import Langlands.Shimura.LevelHeckeHomFinrank

/-! # Non-nilpotence of a spherical compression in a product -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

open Langlands.Conductor Langlands.GeneralLinear Langlands.Jacquet Langlands.PositiveTraceForms

universe u v

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {r : ℕ}

set_option hygiene false in
local notation "G" => GL (Fin (r + 1)) E

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
variable {H J : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [Group J] [TopologicalSpace J]
variable (e : J ≃ₜ* G × H) {P₀ : Subgroup J}
  (P : CompactOpenLevel J) (L : CompactOpenLevel H) {a : ℕ}

set_option hygiene false in
local notation "I" => (⟨principalLevelOpenSubgroup E r a,
  isCompact_principalLevelOpenSubgroup E r a⟩ : CompactOpenLevel G)

variable (hP : P.subgroup.map e.toMulEquiv.toMonoidHom = (I).subgroup.prod L.subgroup)

/-- At a product level the positive principal-level compression acts non-nilpotently
on the refined fixed vectors if the coarser spherical level has a fixed vector. -/
theorem not_isNilpotent_sphericalProductCompression
    (hJac : SphericalCompressionNonNilpotentStatement.{u, v})
    (hP₀ : P₀.map e.toMulEquiv.toMonoidHom =
      (principalLevelOpenSubgroup E r 0).toSubgroup.prod L.subgroup)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ J V)
    (hadm : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hfix : fixedVectors ρ P₀ ≠ ⊥)
    (d : Fin (r + 1) → Eˣ)
    (hd : ∀ i j : Fin (r + 1), i < j →
      ValuativeRel.valuation E (d i : E) < ValuativeRel.valuation E (d j : E))
    (ha : 0 < a) :
    ¬ IsNilpotent (act (fixedVectors ρ P.subgroup)
      (productTensorHomOfEquiv (I).subgroup L.subgroup ℂ e.toMulEquiv hP
        (normalizedDoubleCoset I (Iwasawa.diagonalUnits d) ⊗ₜ[ℂ]
          (1 : LevelHeckeAlgebra ℂ L.subgroup)))) := by
  let σ : Representation ℂ (G × H) V := ρ.comp e.symm.toMonoidHom
  have hσa : IsAdmissible σ := isAdmissible_comp_continuousMulEquiv ρ e.symm hadm
  have hσi : σ.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff ρ e.symm).mpr hirr
  obtain ⟨X, Y, α, β, hαa, hαi, _, _, ⟨F⟩⟩ :=
    admissibleProductFactorization G H V σ hσa hσi
  let τ : Representation ℂ (G × H) (X ⊗[ℂ] Y) :=
    Representation.tprod (α.comp (MonoidHom.fst G H)) (β.comp (MonoidHom.snd G H))
  let f : ρ.Equiv (τ.comp e.toMonoidHom) := Representation.Equiv.mk F.toLinearEquiv fun g => by
    have hf := F.toIntertwiningMap.isIntertwining' (e g)
    change F.toLinearEquiv.toLinearMap.comp (ρ (e.symm (e g))) =
      (τ (e g)).comp F.toLinearEquiv.toLinearMap at hf
    rw [e.symm_apply_apply] at hf
    exact hf
  have : Nontrivial (fixedVectors ρ P₀) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ P₀)
  let y := fixedVectorsOfEquiv e.toMulEquiv hP₀ τ (fixedVectorsMap f.toIntertwiningMap P₀ x)
  have hy : (y : X ⊗[ℂ] Y) ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    exact f.toLinearEquiv.injective (h.trans (map_zero f.toLinearEquiv).symm)
  have hrange := (productFixedVectors G H X Y α β
    (principalLevelOpenSubgroup E r 0).toSubgroup L.subgroup).2
  have hymem : (y : X ⊗[ℂ] Y) ∈ LinearMap.range (TensorProduct.map
      (fixedVectors α (principalLevelOpenSubgroup E r 0).toSubgroup).subtype
      (fixedVectors β L.subgroup).subtype) := by
    rw [hrange]
    exact y.property
  obtain ⟨y₀, hy₀⟩ := LinearMap.mem_range.mp hymem
  have hαfix : ∃ v : X, v ≠ 0 ∧ v ∈ fixedVectors α (principalLevelOpenSubgroup E r 0).toSubgroup := by
    by_contra! h
    have he : (fixedVectors α (principalLevelOpenSubgroup E r 0).toSubgroup).subtype = 0 := by
      ext u
      change (u : X) = 0
      by_contra hn
      exact h u hn u.property
    rw [he, TensorProduct.map_zero_left, LinearMap.zero_apply] at hy₀
    exact hy hy₀.symm
  have hβfix : ∃ w : fixedVectors β L.subgroup, (w : Y) ≠ 0 := by
    by_contra! h
    have he : (fixedVectors β L.subgroup).subtype = 0 := LinearMap.ext h
    rw [he, TensorProduct.map_zero_right, LinearMap.zero_apply] at hy₀
    exact hy hy₀.symm
  obtain ⟨w, hw⟩ := hβfix
  let b := normalizedDoubleCoset I (Iwasawa.diagonalUnits d)
  let φ := productTensorHomOfEquiv (I).subgroup L.subgroup ℂ e.toMulEquiv hP
  let t := φ (b ⊗ₜ[ℂ] (1 : LevelHeckeAlgebra ℂ L.subgroup))
  rintro ⟨k, hk⟩
  obtain ⟨u, hu, hne⟩ := hJac d hd a ha α hαa.1 hαi hαfix k
  let u' : fixedVectors α (I).subgroup := ⟨u, hu⟩
  have hpow (m : ℕ) (z : fixedVectors α (I).subgroup) :
      ((b ^ m) • z).1 =
        (compressionMap α hαa.1 (I).openSubgroup (I).isCompact (Iwasawa.diagonalUnits d) ^ m) z := by
    induction m with
    | zero => rw [pow_zero, one_smul, pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ' b, mul_smul, normalizedDoubleCoset_smul α hαa.1, ih, pow_succ']
      rfl
  let z : fixedVectors (τ.comp e.toMonoidHom) P.subgroup := ⟨u ⊗ₜ[ℂ] w.1, fun l => by
    have hl := hP ▸ Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom l.2
    have hαu : α (e l).1 u = u := hu ⟨(e l).1, hl.1⟩
    have hβw : β (e l).2 w.1 = w.1 := w.property ⟨(e l).2, hl.2⟩
    change TensorProduct.map (α (e l).1) (β (e l).2) (u ⊗ₜ[ℂ] w.1) = _
    rw [TensorProduct.map_tmul, hαu, hβw]⟩
  let j := fixedVectorsHeckeMap P.subgroup f.symm.toIntertwiningMap
  have hj : Function.Injective j := fun z₁ z₂ h =>
    Subtype.ext (f.symm.toLinearEquiv.injective (congrArg Subtype.val h))
  have hzero : (t ^ k) • z = 0 := by
    apply hj
    rw [map_smul, map_zero]
    have ht : act (fixedVectors ρ P.subgroup) (t ^ k) =
        act (fixedVectors ρ P.subgroup) t ^ k :=
      map_pow (Algebra.lsmul ℂ ℂ (fixedVectors ρ P.subgroup)) t k
    rw [hk] at ht
    exact LinearMap.congr_fun ht (j z)
  have htk : t ^ k = φ ((b ^ k) ⊗ₜ[ℂ] (1 : LevelHeckeAlgebra ℂ L.subgroup)) := by
    rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  have heq := (levelHeckeCongr_smul e.toMulEquiv hP τ (t ^ k) z).trans (congrArg Subtype.val hzero)
  rw [htk] at heq
  dsimp only [φ] at heq
  rw [levelHeckeCongr_productTensorHomOfEquiv, productTensorHom_tmul,
    productElement_smul_tmul _ _ α β _ _ u' w _ rfl, one_smul, hpow] at heq
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let q := (TensorProduct.rid ℂ X).toLinearMap ∘ₗ ℓ.lTensor X
  exact hne (by simpa only [q, u', LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, hℓ, one_smul, Submodule.coe_zero, map_zero]
    using congrArg q heq)

end Langlands.Shimura.LevelHecke
