import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Group.GL.DivisionMatrixIwasawa
import Langlands.Group.GL.TriangularParabolic
import Langlands.Representation.RankinSelberg.AnalyticStatement
import Langlands.HarmonicAnalysis.PadicScalarHaarScalingProof

/-!
# Changing the parameter on the compact picture

For a block shape `B` of `N`, `GL_N(F) = P_B K` with `K = GL_N(O_F)`. Multiplying an element
of `I(π, s)` by the function `pk ↦ ∏_i |det p_i|^{t_i - s_i}` gives the element of `I(π, t)`
with the same restriction to `K`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {N : ℕ} (B : BlockShape N)

/-- The Iwasawa decomposition `GL_N(F) = P_B K` for the standard block parabolic and
`K = GL_N(O_F)`. -/
theorem exists_parabolic_mul_maximalCompact (g : GeneralLinear N F.Carrier) :
    ∃ q ∈ B.parabolic F.Carrier, ∃ k ∈ maximalCompact T N, g = q * k := by
  obtain ⟨k, hk, hup⟩ := GeneralLinearGroup.divisionMatrixIwasawa T.Integers
    (RankinSelberg.normalizedAbsoluteValue T)
    (fun a => (T.normalizedAbs_le_one_iff_mem_integers a).symm) N g
  have hk' : k ∈ maximalCompact T N := hk
  exact ⟨g * k, B.mem_parabolic_of_isUpperTriangular _ hup, k⁻¹, inv_mem hk', by group⟩

/-- `K = GL_N(O_F)` as an open subgroup. -/
def maximalCompactOpen :
    letI := T.topology
    OpenSubgroup (GeneralLinear N F.Carrier) :=
  letI := T.topology
  GeneralLinearGroup.integralOpenSubgroup (Fin N) T.Integers T.isOpen_integers

theorem mem_maximalCompactOpen (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    g ∈ maximalCompactOpen T (N := N) ↔ g ∈ maximalCompact T N :=
  Iff.rfl

variable {T B}

/-- The diagonal blocks of an element of `P_B ∩ K` are integral. -/
theorem leviProjection_mem_integralSubgroup (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear N F.Carrier) ∈ maximalCompact T N) (i : Fin B.length) :
    B.leviProjection F.Carrier q i ∈
      GeneralLinearGroup.integralSubgroup (Fin (B.size i)) T.Integers := by
  rw [GeneralLinearGroup.mem_integralSubgroup] at hq ⊢
  refine ⟨fun a b => hq.1 _ _, fun a b => ?_⟩
  have h : (B.leviProjection F.Carrier q i)⁻¹ = B.leviProjection F.Carrier q⁻¹ i := by
    rw [map_inv]
    rfl
  rw [h]
  exact hq.2 _ _

/-- The determinant of an integral matrix lies in the integers. -/
theorem det_mem_integers {n : ℕ} (m : Matrix (Fin n) (Fin n) F.Carrier)
    (hm : ∀ a b, m a b ∈ T.Integers) : m.det ∈ T.Integers := by
  let m' : Matrix (Fin n) (Fin n) T.Integers := fun a b => ⟨m a b, hm a b⟩
  have h : T.Integers.subtype.mapMatrix m' = m := by
    ext a b
    rfl
  rw [← h, ← RingHom.map_det]
  exact (Matrix.det m').property

/-- The determinant norm is trivial on the integral matrices. -/
theorem determinantNorm_eq_one_of_mem_integralSubgroup {n : ℕ} (g : GeneralLinear n F.Carrier)
    (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin n) T.Integers) :
    T.determinantNorm n g = 1 := by
  rw [GeneralLinearGroup.mem_integralSubgroup] at hg
  have h1 : T.normalizedAbs (g.val.det) ≤ 1 :=
    (T.normalizedAbs_le_one_iff_mem_integers _).mpr (det_mem_integers _ hg.1)
  have h2 : T.normalizedAbs ((g⁻¹).val.det) ≤ 1 :=
    (T.normalizedAbs_le_one_iff_mem_integers _).mpr (det_mem_integers _ hg.2)
  have h3 : T.normalizedAbs (g.val.det) * T.normalizedAbs ((g⁻¹).val.det) = 1 := by
    rw [← T.normalizedAbs_mul, ← Matrix.det_mul]
    have : g.val * (g⁻¹).val = 1 := g.mul_inv
    rw [this, Matrix.det_one]
    exact T.normalizedAbs_one
  have h0 : 0 ≤ T.normalizedAbs ((g⁻¹).val.det) := T.normalizedAbs_nonneg _
  have h4 : T.normalizedAbs (g.val.det) = 1 := by
    by_contra hne
    have hlt : T.normalizedAbs (g.val.det) < 1 := lt_of_le_of_ne h1 hne
    have : T.normalizedAbs (g.val.det) * T.normalizedAbs ((g⁻¹).val.det) < 1 := by
      calc _ ≤ T.normalizedAbs (g.val.det) * 1 := mul_le_mul_of_nonneg_left h2
              (T.normalizedAbs_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  apply Units.ext
  apply NNReal.eq
  rw [T.determinantNorm_coe]
  exact h4

variable (T B)

/-- The character `p ↦ ∏_i |det p_i|^{u_i}` of the block parabolic. -/
def parabolicTwist (u : Fin B.length → ℂ) : B.parabolic F.Carrier →* ℂˣ where
  toFun q := ∏ i, T.determinantComplexPower (B.size i) (u i) (B.leviProjection F.Carrier q i)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, Pi.mul_apply, Finset.prod_mul_distrib]

variable {T B}

theorem parabolicTwist_eq_one (u : Fin B.length → ℂ) (q : B.parabolic F.Carrier)
    (hq : (q : GeneralLinear N F.Carrier) ∈ maximalCompact T N) :
    parabolicTwist T B u q = 1 := by
  change ∏ i, T.determinantComplexPower (B.size i) (u i) (B.leviProjection F.Carrier q i) = 1
  refine Finset.prod_eq_one fun i _ => ?_
  apply Units.ext
  rw [T.determinantComplexPower_apply, determinantNorm_eq_one_of_mem_integralSubgroup _
    (leviProjection_mem_integralSubgroup q hq i)]
  simp

/-- Two Iwasawa factorizations of the same element have the same value of the twist. -/
theorem parabolicTwist_eq_of_mul_eq (u : Fin B.length → ℂ) (q₁ q₂ : B.parabolic F.Carrier)
    {k₁ k₂ : GeneralLinear N F.Carrier} (hk₁ : k₁ ∈ maximalCompact T N)
    (hk₂ : k₂ ∈ maximalCompact T N)
    (h : (q₁ : GeneralLinear N F.Carrier) * k₁ = (q₂ : GeneralLinear N F.Carrier) * k₂) :
    parabolicTwist T B u q₁ = parabolicTwist T B u q₂ := by
  have hmem : ((q₂⁻¹ * q₁ : B.parabolic F.Carrier) : GeneralLinear N F.Carrier) ∈
      maximalCompact T N := by
    have : ((q₂⁻¹ * q₁ : B.parabolic F.Carrier) : GeneralLinear N F.Carrier) = k₂ * k₁⁻¹ := by
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem hk₂ (inv_mem hk₁)
  have h1 := parabolicTwist_eq_one u _ hmem
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm

variable (T B)

/-- The function `pk ↦ ∏_i |det p_i|^{u_i}` on `GL_N(F)`, through a chosen Iwasawa
factorization. -/
def iwasawaTwist (u : Fin B.length → ℂ) (g : GeneralLinear N F.Carrier) : ℂˣ :=
  parabolicTwist T B u
    ⟨(exists_parabolic_mul_maximalCompact T B g).choose,
      (exists_parabolic_mul_maximalCompact T B g).choose_spec.1⟩

variable {T B}

theorem iwasawaTwist_mul (u : Fin B.length → ℂ) (q : B.parabolic F.Carrier)
    {k : GeneralLinear N F.Carrier} (hk : k ∈ maximalCompact T N) :
    iwasawaTwist T B u ((q : GeneralLinear N F.Carrier) * k) = parabolicTwist T B u q := by
  obtain ⟨hq, k', hk', h⟩ :=
    (exists_parabolic_mul_maximalCompact T B ((q : GeneralLinear N F.Carrier) * k)).choose_spec
  exact parabolicTwist_eq_of_mul_eq u _ q hk' hk h.symm

theorem iwasawaTwist_parabolic_mul (u : Fin B.length → ℂ) (q : B.parabolic F.Carrier)
    (g : GeneralLinear N F.Carrier) :
    iwasawaTwist T B u ((q : GeneralLinear N F.Carrier) * g) =
      parabolicTwist T B u q * iwasawaTwist T B u g := by
  obtain ⟨hq₀, k, hk, h⟩ := (exists_parabolic_mul_maximalCompact T B g).choose_spec
  set q₀ : B.parabolic F.Carrier := ⟨_, hq₀⟩
  have hg : g = (q₀ : GeneralLinear N F.Carrier) * k := h
  conv_lhs => rw [hg, ← mul_assoc]
  rw [show (q : GeneralLinear N F.Carrier) * (q₀ : GeneralLinear N F.Carrier) =
      ((q * q₀ : B.parabolic F.Carrier) : GeneralLinear N F.Carrier) from rfl,
    iwasawaTwist_mul u _ hk, map_mul]
  rfl

theorem iwasawaTwist_mul_maximalCompact (u : Fin B.length → ℂ) (g : GeneralLinear N F.Carrier)
    {k : GeneralLinear N F.Carrier} (hk : k ∈ maximalCompact T N) :
    iwasawaTwist T B u (g * k) = iwasawaTwist T B u g := by
  obtain ⟨hq₀, k₀, hk₀, h⟩ := (exists_parabolic_mul_maximalCompact T B g).choose_spec
  set q₀ : B.parabolic F.Carrier := ⟨_, hq₀⟩
  have hg : g = (q₀ : GeneralLinear N F.Carrier) * k₀ := h
  conv_lhs => rw [hg, mul_assoc]
  rw [iwasawaTwist_mul u _ (mul_mem hk₀ hk)]
  rfl

theorem iwasawaTwist_of_mem (u : Fin B.length → ℂ) {k : GeneralLinear N F.Carrier}
    (hk : k ∈ maximalCompact T N) : iwasawaTwist T B u k = 1 := by
  have h := iwasawaTwist_mul u (1 : B.parabolic F.Carrier) hk
  rw [map_one] at h
  simpa using h

/-! ### Changing the parameter -/

variable {π : Blocks.{uF, uV} T B}

variable (π) in
/-- The inducing action of `I(π, u)` on `⊗_i π_i`: the half modulus times the block tensor
product of the twisted blocks, through the Levi projection. -/
abbrev inducingAction (u : Fin B.length → ℂ) :
    Representation ℂ (B.parabolic F.Carrier) (BlockTensor T B π) :=
  letI := T.topology
  twist (T.parabolicHalfModulus B)
    ((B.blockTensor (fun i => (twistedBlocks T B π u i).representation)).comp
      (B.leviProjection F.Carrier))

theorem blockTensor_twistedBlocks (u : Fin B.length → ℂ) (m : B.Levi F.Carrier) :
    letI := T.topology
    B.blockTensor (fun i => (twistedBlocks T B π u i).representation) m =
      (∏ i, (T.determinantComplexPower (B.size i) (u i) (m i) : ℂ)) •
        B.blockTensor (fun i => (π i).representation) m := by
  let := T.topology
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, BlockShape.blockTensor_tprod]
  change PiTensorProduct.tprod ℂ (fun i => (T.determinantComplexPower (B.size i) (u i) (m i) : ℂ) •
      (π i).representation (m i) (v i)) = _
  rw [MultilinearMap.map_smul_univ]
  exact congrArg (fun x => (∏ i, (T.determinantComplexPower (B.size i) (u i) (m i) : ℂ)) • x)
    (BlockShape.blockTensor_tprod B (fun i => (π i).representation) m v).symm

theorem inducingAction_eq (s t : Fin B.length → ℂ) (q : B.parabolic F.Carrier) :
    inducingAction π t q =
      (parabolicTwist T B (fun i => t i - s i) q : ℂ) • inducingAction π s q := by
  let := T.topology
  change (T.parabolicHalfModulus B q : ℂ) •
      B.blockTensor (fun i => (twistedBlocks T B π t i).representation)
        (B.leviProjection F.Carrier q) =
    (parabolicTwist T B (fun i => t i - s i) q : ℂ) • ((T.parabolicHalfModulus B q : ℂ) •
      B.blockTensor (fun i => (twistedBlocks T B π s i).representation)
        (B.leviProjection F.Carrier q))
  rw [blockTensor_twistedBlocks, blockTensor_twistedBlocks]
  change (T.parabolicHalfModulus B q : ℂ) • ((∏ i, (T.determinantComplexPower (B.size i) (t i)
      (B.leviProjection F.Carrier q i) : ℂ)) •
        B.blockTensor (fun i => (π i).representation) (B.leviProjection F.Carrier q) :
      Module.End ℂ (BlockTensor T B π)) =
    (parabolicTwist T B (fun i => t i - s i) q : ℂ) • ((T.parabolicHalfModulus B q : ℂ) •
      ((∏ i, (T.determinantComplexPower (B.size i) (s i) (B.leviProjection F.Carrier q i) : ℂ)) •
        B.blockTensor (fun i => (π i).representation) (B.leviProjection F.Carrier q)))
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have hχ : ((parabolicTwist T B (fun i => t i - s i) q : ℂˣ) : ℂ) =
      ∏ i, (T.determinantComplexPower (B.size i) (t i - s i)
        (B.leviProjection F.Carrier q i) : ℂ) := by
    change ((∏ i, T.determinantComplexPower (B.size i) (t i - s i)
      (B.leviProjection F.Carrier q i) : ℂˣ) : ℂ) = _
    rw [Units.coe_prod]
  rw [hχ, show ∀ a b c : ℂ, a * b * c = b * (a * c) from fun a b c => by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Units.val_mul, ← MonoidHom.mul_apply, ← T.determinantComplexPower_add, sub_add_cancel]

/-- The covariance of the elements of `I(π, s)`. -/
theorem inducedEval_parabolic_mul {s : Fin B.length → ℂ} (f : induced T B π s)
    (q : B.parabolic F.Carrier) (x : GeneralLinear N F.Carrier) :
    inducedEval f ((q : GeneralLinear N F.Carrier) * x) = inducingAction π s q (inducedEval f x) :=
  f.1.2 q x

/-- An open subgroup of `K` fixing `f` under right translation. -/
def rightStabilizer {s : Fin B.length → ℂ} (f : induced T B π s) :
    letI := T.topology
    OpenSubgroup (GeneralLinear N F.Carrier) :=
  letI := T.topology
  f.property.choose ⊓ maximalCompactOpen T

theorem rightStabilizer_le {s : Fin B.length → ℂ} (f : induced T B π s)
    {k : GeneralLinear N F.Carrier} (hk : letI := T.topology; k ∈ rightStabilizer f) :
    k ∈ maximalCompact T N :=
  hk.2

theorem inducedEval_mul_rightStabilizer {s : Fin B.length → ℂ} (f : induced T B π s)
    {k : GeneralLinear N F.Carrier} (hk : letI := T.topology; k ∈ rightStabilizer f)
    (x : GeneralLinear N F.Carrier) : inducedEval f (x * k) = inducedEval f x := by
  let := T.topology
  have h := f.property.choose_spec
  exact congrArg (fun F => F.1 x) (h ⟨k, hk.1⟩)

/-- The element of `I(π, t)` with the same restriction to `K` as `f ∈ I(π, s)`:
`g ↦ (∏_i |det p_i|^{t_i - s_i}) f(g)` for `g = p k`. -/
def extendParameter {s : Fin B.length → ℂ} (f : induced T B π s) (t : Fin B.length → ℂ) :
    induced T B π t :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  Induction.smoothFunctionOf (B.parabolic F.Carrier) (inducingAction π t)
    (fun g => ((iwasawaTwist T B (fun i => t i - s i) g : ℂˣ) : ℂ) • inducedEval f g)
    (by
      intro q x
      change ((iwasawaTwist T B (fun i => t i - s i) ((q : GeneralLinear N F.Carrier) * x) :
          ℂˣ) : ℂ) • inducedEval f ((q : GeneralLinear N F.Carrier) * x) =
        inducingAction π t q (((iwasawaTwist T B (fun i => t i - s i) x : ℂˣ) : ℂ) •
          inducedEval f x)
      rw [iwasawaTwist_parabolic_mul, inducedEval_parabolic_mul, map_smul,
        inducingAction_eq s t q, LinearMap.smul_apply, smul_smul, Units.val_mul,
        mul_comm])
    (rightStabilizer f)
    (by
      intro k x
      change ((iwasawaTwist T B (fun i => t i - s i) (x * (k : GeneralLinear N F.Carrier)) :
          ℂˣ) : ℂ) • inducedEval f (x * (k : GeneralLinear N F.Carrier)) =
        ((iwasawaTwist T B (fun i => t i - s i) x : ℂˣ) : ℂ) • inducedEval f x
      rw [iwasawaTwist_mul_maximalCompact _ _ (rightStabilizer_le f k.2),
        inducedEval_mul_rightStabilizer f k.2])

theorem inducedEval_extendParameter {s : Fin B.length → ℂ} (f : induced T B π s)
    (t : Fin B.length → ℂ) (g : GeneralLinear N F.Carrier) :
    inducedEval (extendParameter f t) g =
      ((iwasawaTwist T B (fun i => t i - s i) g : ℂˣ) : ℂ) • inducedEval f g :=
  rfl

theorem compactRestriction_extendParameter {s : Fin B.length → ℂ} (f : induced T B π s)
    (t : Fin B.length → ℂ) :
    compactRestriction (extendParameter f t) = compactRestriction f := by
  funext k
  change inducedEval (extendParameter f t) (k : GeneralLinear N F.Carrier) =
    inducedEval f (k : GeneralLinear N F.Carrier)
  rw [inducedEval_extendParameter, iwasawaTwist_of_mem _ k.property, Units.val_one, one_smul]

theorem inducedEval_extendParameter_mul {s : Fin B.length → ℂ} (f : induced T B π s)
    (t : Fin B.length → ℂ) {k : GeneralLinear N F.Carrier}
    (hk : letI := T.topology; k ∈ rightStabilizer f) (x : GeneralLinear N F.Carrier) :
    inducedEval (extendParameter f t) (x * k) = inducedEval (extendParameter f t) x := by
  rw [inducedEval_extendParameter, inducedEval_extendParameter,
    iwasawaTwist_mul_maximalCompact _ _ (rightStabilizer_le f hk),
    inducedEval_mul_rightStabilizer f hk]

end Langlands.NormalizedIntertwining
