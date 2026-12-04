import Langlands.BaseChange.AuxiliaryBetaCharacter
import Langlands.BaseChange.AuxiliaryPowerTwist
import Langlands.BaseChange.AuxiliaryCharacterGluing

/-!
# The inducing character

Over a nonarchimedean local field `K` with uniformizer `ϖ`, let `n` be a nonempty finite index
type with `N = card n`, `ζ ∈ M_n(O)` and `a ≥ 1`. Assume that the character `χ'` of `Kˣ` is
smooth (open kernel), that the additive character `ψ` of `K` is trivial on `ϖ O`, that `N ≠ 0`
in `K`, and that no nontrivial `N`-th root of unity in `Kˣ` is congruent to `1` modulo `ϖ^a`.
Under these hypotheses, `exists_inducingCharacter` constructs a character `Λ` of the inducing
group `Kˣ O[ζ]^× K_a` with open kernel, with prescribed values on the scalars,
`Λ(z) = χ'(z)⁻¹`, and with restriction `ψ_β · (λ ∘ det)` to `K_a`, where `β = ϖ^{1-2a} ζ` and
`λ` is a character of `Kˣ` with open kernel. The variant `exists_inducingCharacter_of_twist`
takes `λ` as given, subject to a compatibility condition on the scalars in `K_a`. This realizes
the inducing characters of Henniart–Herb, Appendix A.1 (printed pp. 185–186), twisted as in the
Library statement `Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement`.
-/

noncomputable section

open Polynomial ValuativeRel Topology Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : Type v} [Fintype n] [DecidableEq n]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem continuous_scalar [IsTopologicalRing K] :
    Continuous (Matrix.GeneralLinearGroup.scalar n : Kˣ →* Matrix.GeneralLinearGroup n K) := by
  apply Continuous.units_map
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_if_const _ (fun _ => continuous_id) (fun _ => continuous_const)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem scalar_injective [Nonempty n] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar n : Kˣ →* Matrix.GeneralLinearGroup n K) := by
  intro z w h
  obtain ⟨i⟩ := ‹Nonempty n›
  apply Units.ext
  have := congrArg (fun g : Matrix.GeneralLinearGroup n K => g i i) h
  simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem det_scalar (z : Kˣ) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar n z) = z ^ Fintype.card n := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ]

theorem scalar_mem_inducingGroup (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ)
    (z : Kˣ) : Matrix.GeneralLinearGroup.scalar n z ∈ inducingGroup ζ hϖ a :=
  ⟨z, 1, (inducingCore ζ hϖ a).one_mem, by simp⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A scalar lying in the image of `GL_n(O)` is the scalar of a unit of `O`, and lies in
`polyUnits ζ`. -/
theorem scalar_mem_polyUnits_of_mem_range [Nonempty n] (ζ : Matrix n n 𝒪[K]) {z : Kˣ}
    (hz : Matrix.GeneralLinearGroup.scalar n z ∈ (integralMap (K := K) (n := n)).range) :
    Matrix.GeneralLinearGroup.scalar n z ∈ polyUnits ζ := by
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [mem_range_integralMap_iff] at hz
  have hz1 : (z : K) ∈ 𝒪[K] := by
    have := hz.1 i i
    simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this
  have hz2 : ((z⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
    have := hz.2 i i
    rw [← map_inv] at this
    simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using this
  let u : 𝒪[K]ˣ := ⟨⟨z, hz1⟩, ⟨_, hz2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨Matrix.GeneralLinearGroup.scalar n u, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, ?_⟩
  · change ((Matrix.GeneralLinearGroup.scalar n u : Matrix.GeneralLinearGroup n 𝒪[K]) :
        Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ}
    rw [Matrix.GeneralLinearGroup.coe_scalar]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin 𝒪[K] {ζ}) (u : 𝒪[K])
  · change (((Matrix.GeneralLinearGroup.scalar n u)⁻¹ : Matrix.GeneralLinearGroup n 𝒪[K]) :
        Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ}
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin 𝒪[K] {ζ}) ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])
  · apply Units.ext
    ext i' j'
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply, u]
    split_ifs <;> simp

section ScalarMul

variable {L : Type*} [Field L]

/-- The subgroup `Lˣ H` of products of scalars with elements of `H`. -/
def scalarMul (H : Subgroup (Matrix.GeneralLinearGroup n L)) :
    Subgroup (Matrix.GeneralLinearGroup n L) where
  carrier := {g | ∃ z : Lˣ, ∃ h ∈ H, g = Matrix.GeneralLinearGroup.scalar n z * h}
  mul_mem' := by
    rintro _ _ ⟨z₁, h₁, hh₁, rfl⟩ ⟨z₂, h₂, hh₂, rfl⟩
    refine ⟨z₁ * z₂, h₁ * h₂, H.mul_mem hh₁ hh₂, ?_⟩
    rw [map_mul, mul_assoc, ← mul_assoc h₁, (Matrix.GeneralLinearGroup.scalar_commute z₂ h₁).symm]
    group
  one_mem' := ⟨1, 1, H.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨z, h, hh, rfl⟩
    refine ⟨z⁻¹, h⁻¹, H.inv_mem hh, ?_⟩
    rw [mul_inv_rev, map_inv]
    exact (Commute.inv_inv (Matrix.GeneralLinearGroup.scalar_commute z h : Commute _ _)).eq.symm

theorem mem_scalarMul {H : Subgroup (Matrix.GeneralLinearGroup n L)}
    {g : Matrix.GeneralLinearGroup n L} :
    g ∈ scalarMul H ↔ ∃ z : Lˣ, ∃ h ∈ H, g = Matrix.GeneralLinearGroup.scalar n z * h :=
  Iff.rfl

theorem le_scalarMul (H : Subgroup (Matrix.GeneralLinearGroup n L)) : H ≤ scalarMul H :=
  fun h hh => ⟨1, h, hh, by simp⟩

theorem scalar_mem_scalarMul (H : Subgroup (Matrix.GeneralLinearGroup n L)) (z : Lˣ) :
    Matrix.GeneralLinearGroup.scalar n z ∈ scalarMul H :=
  ⟨z, 1, H.one_mem, by simp⟩

theorem scalarMul_mono {H H' : Subgroup (Matrix.GeneralLinearGroup n L)} (h : H ≤ H') :
    scalarMul H ≤ scalarMul H' := by
  rintro _ ⟨z, g, hg, rfl⟩
  exact ⟨z, g, h hg, rfl⟩

theorem scalarMul_comm {H : Subgroup (Matrix.GeneralLinearGroup n L)}
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) {x y : Matrix.GeneralLinearGroup n L}
    (hx : x ∈ scalarMul H) (hy : y ∈ scalarMul H) : x * y = y * x := by
  obtain ⟨z₁, h₁, hh₁, rfl⟩ := hx
  obtain ⟨z₂, h₂, hh₂, rfl⟩ := hy
  have c1 := Matrix.GeneralLinearGroup.scalar_commute z₂ h₁
  have c2 := Matrix.GeneralLinearGroup.scalar_commute z₁ h₂
  have c3 := hH h₁ hh₁ h₂ hh₂
  have c4 : Matrix.GeneralLinearGroup.scalar n z₁ * Matrix.GeneralLinearGroup.scalar n z₂ =
      Matrix.GeneralLinearGroup.scalar n z₂ * Matrix.GeneralLinearGroup.scalar n z₁ := by
    rw [← map_mul, ← map_mul, mul_comm]
  calc Matrix.GeneralLinearGroup.scalar n z₁ * h₁ * (Matrix.GeneralLinearGroup.scalar n z₂ * h₂)
      = (Matrix.GeneralLinearGroup.scalar n z₁ * Matrix.GeneralLinearGroup.scalar n z₂) *
          (h₁ * h₂) := by rw [mul_assoc, ← mul_assoc h₁, ← c1]; group
    _ = (Matrix.GeneralLinearGroup.scalar n z₂ * Matrix.GeneralLinearGroup.scalar n z₁) *
          (h₂ * h₁) := by rw [c4, c3]
    _ = _ := by rw [mul_assoc, ← mul_assoc (Matrix.GeneralLinearGroup.scalar n z₁) h₂ h₁, c2]; group

theorem scalarMul_inducingCore_eq (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (a : ℕ) : scalarMul (inducingCore ζ hϖ a : Subgroup (Matrix.GeneralLinearGroup n K)) =
      inducingGroup ζ hϖ a :=
  rfl

end ScalarMul

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem mem_ker_levelIdeal_iff {ϖ : 𝒪[K]} (a : ℕ) (g : Matrix.GeneralLinearGroup n 𝒪[K]) :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (levelIdeal ϖ a))).ker ↔
      ∀ i j, g i j - (1 : Matrix n n 𝒪[K]) i j ∈ levelIdeal ϖ a := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i j
    have := congrArg (fun x : Matrix.GeneralLinearGroup n (𝒪[K] ⧸ levelIdeal ϖ a) => x i j) h
    rw [← Ideal.Quotient.eq]
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this
  · intro h
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have := (Ideal.Quotient.eq).2 (h i j)
    simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.one_apply] using this

theorem principalCongruence_antitone {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a b : ℕ} (hab : a ≤ b) :
    (principalCongruence (n := n) hϖ b : Subgroup (Matrix.GeneralLinearGroup n K)) ≤
      principalCongruence (n := n) hϖ a := by
  apply Subgroup.map_mono
  intro g hg
  rw [mem_ker_levelIdeal_iff] at hg ⊢
  intro i j
  have hle : levelIdeal ϖ b ≤ levelIdeal ϖ a := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow ϖ hab
  exact hle (hg i j)

theorem betaChar_eq_one_of_mem {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (a : ℕ) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1) (β : Matrix n n K)
    (hβ : β ∈ powerLattice ϖ ((1 : ℤ) - 2 * a)) (k : principalCongruence (n := n) hϖ a)
    (hk : (k : Matrix.GeneralLinearGroup n K) ∈ principalCongruence (n := n) hϖ (2 * a)) :
    betaChar hϖ a ψ hψ β hβ k = 1 := by
  rw [betaChar_apply]
  apply hψ
  have h1 := sub_one_mem_of_mem_principalCongruence hϖ hk
  have hβ' : β ∈ powerLattice ϖ (1 - ((2 * a : ℕ) : ℤ)) := by
    push_cast
    exact hβ
  exact trace_mul_mem_of_mem_powerLattice hϖ hβ' h1

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem scalar_conj (z : Kˣ) (m : Matrix.GeneralLinearGroup n K) :
    (Matrix.GeneralLinearGroup.scalar n z)⁻¹ * m * Matrix.GeneralLinearGroup.scalar n z = m := by
  rw [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute z m, ← mul_assoc, inv_mul_cancel,
    one_mul]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem commute_of_mem_polyUnits {ζ : Matrix n n 𝒪[K]} {c : Matrix.GeneralLinearGroup n K}
    (hc : c ∈ polyUnits ζ) : Commute (c : Matrix n n K) (ζ.map 𝒪[K].subtype) := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hc
  have hu1 := ((Submonoid.mem_units_iff _ _).1 hu).1
  change (u : Matrix n n 𝒪[K]) ∈ Algebra.adjoin 𝒪[K] {ζ} at hu1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hu1
  obtain ⟨p, hp⟩ := hu1
  rw [integralMap_val]
  change Commute ((u : Matrix n n 𝒪[K]).map 𝒪[K].subtype) (ζ.map 𝒪[K].subtype)
  rw [← hp]
  change Commute (𝒪[K].subtype.mapMatrix (aeval ζ p)) (𝒪[K].subtype.mapMatrix ζ)
  exact (commute_aeval_self ζ p).map _

section Construction

variable [Nonempty n]

/-- **Inducing characters with a prescribed twist.** Let `n` be nonempty, `a ≥ 1`, and let `ψ`
be trivial on `ϖ O`. Given characters `χ'` and `λ` of `Kˣ`, `λ` with open kernel, such that
`χ'(z)⁻¹ = ψ_β(z) λ(z^N)` for scalars `z ∈ K_a`, there is a character `Λ` of `J` with open
kernel, equal to `χ'⁻¹` on the scalars and to `ψ_β · (λ ∘ det)` on `K_a`. -/
theorem exists_inducingCharacter_of_twist (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1)
    (χ' : Kˣ →* Circle) (l : Kˣ →* Circle) (hl : IsOpen ((l.ker : Subgroup Kˣ) : Set Kˣ))
    (hcomp : ∀ (z : Kˣ) (hz : Matrix.GeneralLinearGroup.scalar n z ∈
        principalCongruence (n := n) hϖ a),
      (χ' z)⁻¹ = betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a))
        ⟨_, hz⟩ * l (z ^ Fintype.card n)) :
    ∃ (Λ : inducingGroup ζ hϖ a →* Circle),
      IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)) ∧
      (∀ z : Kˣ, Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ = (χ' z)⁻¹) ∧
      ∀ (k : Matrix.GeneralLinearGroup n K) (hk : k ∈ principalCongruence (n := n) hϖ a),
        Λ ⟨k, inducingCore_le_inducingGroup ζ hϖ a
            (principalCongruence_le_inducingCore ζ hϖ a hk)⟩ =
          betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ *
            l (Matrix.GeneralLinearGroup.det k) := by
  classical
  set Ka : Subgroup (Matrix.GeneralLinearGroup n K) :=
    (principalCongruence (n := n) hϖ a).toSubgroup with hKa
  set ψβ := betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) with hψβ
  -- the character of `K_a`
  let χK : Ka →* Circle := ψβ * l.comp (Matrix.GeneralLinearGroup.det.comp Ka.subtype)
  have hχK : ∀ k : Ka, χK k = ψβ k * l (Matrix.GeneralLinearGroup.det (k : Matrix.GeneralLinearGroup n K)) :=
    fun k => rfl
  -- the scalar character
  set Zr : Subgroup (Matrix.GeneralLinearGroup n K) := (Matrix.GeneralLinearGroup.scalar n).range
  let eZ : Kˣ ≃* Zr := MonoidHom.ofInjective (scalar_injective (K := K) (n := n))
  let θZ : Zr →* Circle := (χ'⁻¹).comp eZ.symm.toMonoidHom
  have hθZ : ∀ (z : Kˣ) (h : Matrix.GeneralLinearGroup.scalar n z ∈ Zr),
      θZ ⟨_, h⟩ = (χ' z)⁻¹ := by
    intro z h
    have e : (⟨_, h⟩ : Zr) = eZ z := rfl
    rw [e]
    change (χ'⁻¹) (eZ.symm (eZ z)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  -- `θ₀` on `C = Kˣ (O[ζ]^× ∩ K_a)`
  set N₀ : Subgroup (Matrix.GeneralLinearGroup n K) := polyUnits ζ ⊓ Ka
  set C := scalarMul N₀
  let χN : N₀ →* Circle := χK.comp (Subgroup.inclusion inf_le_right)
  obtain ⟨θ₀, hθ₀⟩ := CharacterGluing.exists_char_of_mul C Zr N₀
    (by rintro _ ⟨z, rfl⟩; exact scalar_mem_scalarMul N₀ z) (le_scalarMul N₀)
    (by rintro g ⟨z, h, hh, rfl⟩; exact ⟨_, ⟨z, rfl⟩, h, hh, rfl⟩)
    (by rintro b ⟨z, rfl⟩ m hm; rw [scalar_conj]; exact hm)
    θZ χN
    (by
      rintro x ⟨z, rfl⟩ hxN
      refine Eq.trans (hθZ z _) ?_
      change (χ' z)⁻¹ = χK ⟨_, hxN.2⟩
      rw [hχK, det_scalar]
      exact hcomp z hxN.2)
    (by
      rintro b ⟨z, rfl⟩ m hm
      congr 1
      exact Subtype.ext (scalar_conj z m))
  -- `θ` on `B = Kˣ O[ζ]^×`
  set B := scalarMul (polyUnits ζ)
  have hCB : C ≤ B := scalarMul_mono inf_le_left
  have hBcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := fun x hx y hy =>
    scalarMul_comm (fun x hx y hy => polyUnits_comm ζ hx hy) hx hy
  let : CommGroup B :=
    { (inferInstance : Group B) with mul_comm := fun x y => Subtype.ext (hBcomm x x.2 y y.2) }
  let : CommGroup C :=
    { (inferInstance : Group C) with
      mul_comm := fun x y => Subtype.ext (hBcomm x (hCB x.2) y (hCB y.2)) }
  obtain ⟨θ, hθ⟩ := Plancherel.exists_circle_character_extension (Subgroup.inclusion hCB)
    (Subgroup.inclusion_injective hCB) θ₀
  have hθC : ∀ (x : Matrix.GeneralLinearGroup n K) (hx : x ∈ C), θ ⟨x, hCB hx⟩ = θ₀ ⟨x, hx⟩ :=
    fun x hx => DFunLike.congr_fun hθ ⟨x, hx⟩
  -- `Λ` on the inducing group
  have hrange : ∀ g ∈ Ka, g ∈ (integralMap (K := K) (n := n)).range := by
    rintro g hg
    obtain ⟨g', -, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨g', rfl⟩
  have hrangeP : ∀ g ∈ polyUnits ζ, g ∈ (integralMap (K := K) (n := n)).range := by
    rintro g hg
    obtain ⟨g', -, rfl⟩ := Subgroup.mem_map.1 hg
    exact ⟨g', rfl⟩
  obtain ⟨Λ, hΛ⟩ := CharacterGluing.exists_char_of_mul (inducingGroup ζ hϖ a) B Ka
    (scalarMul_mono (polyUnits_le_inducingCore ζ hϖ a))
    (fun k hk => inducingCore_le_inducingGroup ζ hϖ a (principalCongruence_le_inducingCore ζ hϖ a hk))
    (by
      rintro g ⟨z, k, hk, rfl⟩
      obtain ⟨c, hc, k', hk', rfl⟩ := exists_polyUnits_mul_of_mem_inducingCore ζ hϖ ha hk
      exact ⟨_, ⟨z, c, hc, rfl⟩, k', hk', by rw [mul_assoc]⟩)
    (by
      rintro b ⟨z, c, hc, rfl⟩ k hk
      have e : (Matrix.GeneralLinearGroup.scalar n z * c)⁻¹ * k *
          (Matrix.GeneralLinearGroup.scalar n z * c) = c⁻¹ * k * c := by
        rw [mul_inv_rev]
        calc c⁻¹ * (Matrix.GeneralLinearGroup.scalar n z)⁻¹ * k *
              (Matrix.GeneralLinearGroup.scalar n z * c)
            = c⁻¹ * ((Matrix.GeneralLinearGroup.scalar n z)⁻¹ * k *
                Matrix.GeneralLinearGroup.scalar n z) * c := by group
          _ = c⁻¹ * k * c := by rw [scalar_conj]
      rw [e]
      obtain ⟨u, -, rfl⟩ := Subgroup.mem_map.1 hc
      obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
      refine ⟨u⁻¹ * k' * u, ?_, by simp only [map_mul, map_inv]⟩
      have := (MonoidHom.normal_ker _).conj_mem k' hk' u⁻¹
      rwa [inv_inv] at this)
    θ χK
    (by
      rintro x ⟨z, c, hc, rfl⟩ hxK
      have hsz : Matrix.GeneralLinearGroup.scalar n z ∈ (integralMap (K := K) (n := n)).range := by
        have h1 := hrange _ hxK
        have h2 := hrangeP c hc
        have := (integralMap (K := K) (n := n)).range.mul_mem h1
          ((integralMap (K := K) (n := n)).range.inv_mem h2)
        rwa [mul_inv_cancel_right] at this
      have hxP : Matrix.GeneralLinearGroup.scalar n z * c ∈ polyUnits ζ :=
        (polyUnits ζ).mul_mem (scalar_mem_polyUnits_of_mem_range ζ hsz) hc
      have hxC : Matrix.GeneralLinearGroup.scalar n z * c ∈ C := le_scalarMul N₀ ⟨hxP, hxK⟩
      rw [hθC _ hxC]
      have h1 := hθ₀ 1 ⟨1, map_one _⟩ (Matrix.GeneralLinearGroup.scalar n z * c) ⟨hxP, hxK⟩
      have e1 : (⟨Matrix.GeneralLinearGroup.scalar n z * c, hxC⟩ : C) =
          ⟨1 * (Matrix.GeneralLinearGroup.scalar n z * c), by rw [one_mul]; exact hxC⟩ :=
        Subtype.ext (one_mul _).symm
      rw [e1, h1]
      have e2 : θZ ⟨1, ⟨1, map_one _⟩⟩ = 1 := map_one θZ
      rw [e2, one_mul]
      rfl)
    (by
      rintro b ⟨z, c, hc, rfl⟩ k hk
      rw [hχK, hχK]
      congr 1
      · rw [betaChar_apply, betaChar_apply]
        congr 1
        set bb : Matrix.GeneralLinearGroup n K := Matrix.GeneralLinearGroup.scalar n z * c
          with hbb
        set β : Matrix n n K := ((ϖ : K) ^ ((1 : ℤ) - 2 * a)) • ζ.map 𝒪[K].subtype
        have hcomm : Commute (bb : Matrix n n K) β := by
          rw [hbb, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
          refine Commute.mul_left ?_ ?_
          · exact Matrix.scalar_commute _ (fun r' => Commute.all _ _) _
          · exact (commute_of_mem_polyUnits hc).smul_right _
        have hBB : ((bb⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * (bb : Matrix n n K) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hBB' : (bb : Matrix n n K) * ((bb⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        change (β * (((bb⁻¹ * k * bb : Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1)).trace =
          (β * ((k : Matrix n n K) - 1)).trace
        have e1 : ((bb⁻¹ * k * bb : Matrix.GeneralLinearGroup n K) : Matrix n n K) - 1 =
            ((bb⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * ((k : Matrix n n K) - 1) *
              (bb : Matrix n n K) := by
          rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, hBB]
        rw [e1, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc, hcomm.eq,
          mul_assoc, mul_assoc, ← mul_assoc (bb : Matrix n n K), hBB', one_mul]
      · have hdet : Matrix.GeneralLinearGroup.det ((Matrix.GeneralLinearGroup.scalar n z * c)⁻¹ *
            k * (Matrix.GeneralLinearGroup.scalar n z * c)) = Matrix.GeneralLinearGroup.det k := by
          rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det _)⁻¹, mul_assoc,
            inv_mul_cancel, mul_one]
        change l (Matrix.GeneralLinearGroup.det ((Matrix.GeneralLinearGroup.scalar n z * c)⁻¹ *
          k * (Matrix.GeneralLinearGroup.scalar n z * c))) = l (Matrix.GeneralLinearGroup.det k)
        rw [hdet])
  have hθ1 : θ ⟨1, B.one_mem⟩ = 1 := map_one θ
  refine ⟨Λ, ?_, ?_, ?_⟩
  · set V : Subgroup (inducingGroup ζ hϖ a) :=
      ((principalCongruence (n := n) hϖ (2 * a)).toSubgroup ⊓
        l.ker.comap Matrix.GeneralLinearGroup.det).comap (inducingGroup ζ hϖ a).subtype
    have hVo : IsOpen (V : Set (inducingGroup ζ hϖ a)) :=
      ((principalCongruence (n := n) hϖ (2 * a)).isOpen.inter
        (hl.preimage Matrix.GeneralLinearGroup.continuous_det)).preimage continuous_subtype_val
    refine Subgroup.isOpen_mono ?_ hVo
    rintro x ⟨hx1, hx2⟩
    have hx1' : (x : Matrix.GeneralLinearGroup n K) ∈ principalCongruence (n := n) hϖ (2 * a) :=
      hx1
    have hx2' : Matrix.GeneralLinearGroup.det (x : Matrix.GeneralLinearGroup n K) ∈ l.ker := hx2
    rw [MonoidHom.mem_ker]
    have hxK : (x : Matrix.GeneralLinearGroup n K) ∈ Ka :=
      principalCongruence_antitone hϖ (by omega) hx1'
    have h1 : Λ x = θ ⟨1, B.one_mem⟩ * χK ⟨x, hxK⟩ := by
      convert hΛ 1 B.one_mem (x : Matrix.GeneralLinearGroup n K) hxK using 2
      exact Subtype.ext (one_mul _).symm
    rw [h1, hθ1, one_mul, hχK]
    have h2 : ψβ ⟨x, hxK⟩ = 1 := by
      rw [hψβ]
      exact betaChar_eq_one_of_mem hϖ a ψ hψ _
        (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨x, hxK⟩ hx1'
    rw [h2, one_mul]
    exact hx2'
  · intro z
    have h1 : Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ =
        θ ⟨_, scalar_mem_scalarMul _ z⟩ * χK ⟨1, Ka.one_mem⟩ := by
      convert hΛ (Matrix.GeneralLinearGroup.scalar n z) (scalar_mem_scalarMul _ z) 1 Ka.one_mem
        using 2
      exact Subtype.ext (mul_one _).symm
    rw [h1]
    have hχ1 : χK ⟨1, Ka.one_mem⟩ = 1 := map_one χK
    rw [hχ1, mul_one, hθC _ (scalar_mem_scalarMul N₀ z)]
    have h2 : θ₀ ⟨_, scalar_mem_scalarMul N₀ z⟩ = θZ ⟨_, ⟨z, rfl⟩⟩ * χN ⟨1, N₀.one_mem⟩ := by
      convert hθ₀ (Matrix.GeneralLinearGroup.scalar n z) ⟨z, rfl⟩ 1 N₀.one_mem using 2
      exact Subtype.ext (mul_one _).symm
    rw [h2]
    have hχN1 : χN ⟨1, N₀.one_mem⟩ = 1 := map_one χN
    rw [hχN1, mul_one]
    exact hθZ z _
  · intro k hk
    have h1 : Λ ⟨k, inducingCore_le_inducingGroup ζ hϖ a
        (principalCongruence_le_inducingCore ζ hϖ a hk)⟩ = θ ⟨1, B.one_mem⟩ * χK ⟨k, hk⟩ := by
      convert hΛ 1 B.one_mem k hk using 2
      exact Subtype.ext (one_mul _).symm
    rw [h1, hθ1, one_mul]
    rfl

/-- **The inducing character.** Let `n` be nonempty with `N = card n`, let `a ≥ 1`, let `ψ` be
trivial on `ϖ O`, and let `χ'` be a character of `Kˣ` with open kernel. Assume `N ≠ 0` in `K`
(`hNK`) and that no nontrivial `N`-th root of unity in `Kˣ` is congruent to `1` modulo `ϖ^a`
(`hA1`). Then there are a character `Λ` of the inducing group with open kernel and a character
`λ` of `Kˣ` with open kernel such that `Λ(z) = χ'(z)⁻¹` on scalars and
`Λ(k) = ψ_β(k) λ(det k)` on `K_a`, where `β = ϖ^{1-2a} ζ`. -/
theorem exists_inducingCharacter (ζ : Matrix n n 𝒪[K]) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    {a : ℕ} (ha : 1 ≤ a) (ψ : AddChar K Circle)
    (hψ : ∀ t ∈ maximalIdealInField 𝒪[K] K, ψ t = 1)
    (χ' : Kˣ →* Circle) (hχ' : IsOpen ((χ'.ker : Subgroup Kˣ) : Set Kˣ))
    (hNK : (Fintype.card n : K) ≠ 0)
    (hA1 : ∀ z : Kˣ, z ^ Fintype.card n = 1 →
      Matrix.GeneralLinearGroup.scalar n z ∈ principalCongruence (n := n) hϖ a → z = 1) :
    ∃ (Λ : inducingGroup ζ hϖ a →* Circle) (l : Kˣ →* Circle),
      IsOpen ((Λ.ker : Subgroup (inducingGroup ζ hϖ a)) : Set (inducingGroup ζ hϖ a)) ∧
      IsOpen ((l.ker : Subgroup Kˣ) : Set Kˣ) ∧
      (∀ z : Kˣ, Λ ⟨_, scalar_mem_inducingGroup ζ hϖ a z⟩ = (χ' z)⁻¹) ∧
      ∀ (k : Matrix.GeneralLinearGroup n K) (hk : k ∈ principalCongruence (n := n) hϖ a),
        Λ ⟨k, inducingCore_le_inducingGroup ζ hϖ a
            (principalCongruence_le_inducingCore ζ hϖ a hk)⟩ =
          betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) ⟨k, hk⟩ *
            l (Matrix.GeneralLinearGroup.det k) := by
  classical
  set Ka : Subgroup (Matrix.GeneralLinearGroup n K) :=
    (principalCongruence (n := n) hϖ a).toSubgroup with hKa
  set ψβ := betaChar hϖ a ψ hψ _ (smul_mem_powerLattice_neg ζ ϖ ((1 : ℤ) - 2 * a)) with hψβ
  -- the twisting character `l`
  set Ua : Subgroup Kˣ := Ka.comap (Matrix.GeneralLinearGroup.scalar n) with hUa
  have hUaopen : IsOpen (Ua : Set Kˣ) :=
    (principalCongruence (n := n) hϖ a).isOpen.preimage continuous_scalar
  let sc : Ua →* Ka := ((Matrix.GeneralLinearGroup.scalar n).comp Ua.subtype).codRestrict Ka
    (fun z => z.2)
  let δ : Ua →* Circle := (χ'.comp Ua.subtype)⁻¹ * (ψβ.comp sc)⁻¹
  have hδapply : ∀ z : Ua, δ z = (χ' z)⁻¹ * (ψβ (sc z))⁻¹ := fun z => rfl
  have hδ : IsOpen ((δ.ker : Subgroup Ua) : Set Ua) := by
    set V : Subgroup Ua := (χ'.ker.comap Ua.subtype) ⊓
      ((principalCongruence (n := n) hϖ (2 * a) : Subgroup (Matrix.GeneralLinearGroup n K)).comap
        ((Matrix.GeneralLinearGroup.scalar n).comp Ua.subtype))
    have hVo : IsOpen (V : Set Ua) := by
      apply IsOpen.inter
      · exact hχ'.preimage continuous_subtype_val
      · exact (principalCongruence (n := n) hϖ (2 * a)).isOpen.preimage
          (continuous_scalar.comp continuous_subtype_val)
    refine Subgroup.isOpen_mono ?_ hVo
    rintro z ⟨hz1, hz2⟩
    rw [MonoidHom.mem_ker, hδapply]
    have e1 : χ' z = 1 := hz1
    have e2 : ψβ (sc z) = 1 := betaChar_eq_one_of_mem hϖ a ψ hψ _ _ (sc z) hz2
    rw [e1, e2, inv_one, mul_one]
  obtain ⟨l, hl, hlδ⟩ := exists_powerTwist hNK Ua hUaopen (fun z hz hzN => hA1 z hzN hz) δ hδ
  obtain ⟨Λ, h1, h2, h3⟩ := exists_inducingCharacter_of_twist ζ hϖ ha ψ hψ χ' l hl
    (fun z hz => by
      have h := hlδ ⟨z, hz⟩
      rw [hδapply] at h
      change (χ' z)⁻¹ = ψβ (sc ⟨z, hz⟩) * l (z ^ Fintype.card n)
      rw [h, mul_comm (χ' z)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul])
  exact ⟨Λ, l, h1, hl, h2, h3⟩

end Construction

end Langlands.BaseChange.ResidueRigidity
