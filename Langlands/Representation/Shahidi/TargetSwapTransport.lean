import Langlands.Representation.Shahidi.Induction

/-! # Shahidi's target induction as a source induction of the exchanged pair

`I(-s, π₂ ⊗ π₁)` on `GL_(m+n)(F)` is induced from the swapped shape, which is the rank
transport of `twoBlocks n m`. Precomposition with `swapRank m n` sends it to the source
induction `I(-s, π₂ ⊗ π₁)` of the exchanged pair on `GL_(n+m)(F)`, compatibly with the
two actions. -/

noncomputable section

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℂ)
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable (π₁ : Representation ℂ (GeneralLinear m F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear n F.Carrier) V₂)

/-- The inducing representation of the exchanged pair at `-s`: for `g` in the standard
parabolic of type `(n, m)` with diagonal blocks `g₁ ∈ GL_n`, `g₂ ∈ GL_m`, it acts by
`|det g₁|^((m-s)/2) |det g₂|^((s-n)/2) (π₂(g₁) ⊗ π₁(g₂))`. -/
theorem shahidiSwapInducing_apply (g : (twoBlocks n m hn hm).parabolic F.Carrier)
    (v : PiTensorProduct ℂ (pairCarrier V₂ V₁)) :
    twist (T.parabolicHalfModulus (twoBlocks n m hn hm))
        (((twoBlocks n m hn hm).blockTensor (T.shahidiTwistedPair (-s) π₂ π₁)).comp
          ((twoBlocks n m hn hm).leviProjection F.Carrier)) g v =
      ((((T.normalizedAbs
              (Matrix.det ((twoBlocks n m hn hm).leviProjection F.Carrier g 0).val) : ℝ) : ℂ) ^
            ((m - s) / 2)) *
          (((T.normalizedAbs
              (Matrix.det ((twoBlocks n m hn hm).leviProjection F.Carrier g 1).val) : ℝ) : ℂ) ^
            ((s - n) / 2))) •
        (twoBlocks n m hn hm).blockTensor (pairFamily π₂ π₁)
          ((twoBlocks n m hn hm).leviProjection F.Carrier g) v := by
  change ((NNReal.sqrt (T.leviModulus (twoBlocks n m hn hm)
      ((twoBlocks n m hn hm).leviProjection F.Carrier g) : NNReal) : ℝ) : ℂ) •
    (twoBlocks n m hn hm).blockTensor
      (pairFamily (twist (T.determinantComplexPower n (-s / 2)) π₂)
        (twist (T.determinantComplexPower m (-(-s / 2))) π₁)) _ v = _
  rw [blockTensor_pairFamily_twist, LinearMap.smul_apply, smul_smul]
  congr 1
  rw [T.leviModulus_twoBlocks]
  erw [T.determinantComplexPower_apply, T.determinantComplexPower_apply]
  refine (sqrt_mul_cpow_mul_cpow
    (T.determinantNorm n ((twoBlocks n m hn hm).leviProjection F.Carrier g 0))
    (T.determinantNorm m ((twoBlocks n m hn hm).leviProjection F.Carrier g 1)) n m
    (-s / 2) (-(-s / 2))).trans ?_
  rw [show -s / 2 + (m : ℂ) / 2 = (m - s) / 2 by ring,
    show -(-s / 2) - (n : ℂ) / 2 = (s - n) / 2 by ring]
  rfl

/-- The function `x ↦ f(swapRank x)` on `GL_(n+m)(F)` attached to a vector `f` of
`I(-s, π₂ ⊗ π₁)` on `GL_(m+n)(F)`. -/
def shahidiTargetSwapFunction (f : T.ShahidiTargetSpace hm hn s π₁ π₂)
    (x : GeneralLinear (n + m) F.Carrier) : PiTensorProduct ℂ (pairCarrier V₂ V₁) :=
  T.shahidiTargetEval hm hn s π₁ π₂ f (swapRank m n F.Carrier x)

/-- The transported function is covariant for the source induction of the exchanged pair. -/
theorem shahidiTargetSwapFunction_covariant (f : T.ShahidiTargetSpace hm hn s π₁ π₂)
    (g : (twoBlocks n m hn hm).parabolic F.Carrier) (x : GeneralLinear (n + m) F.Carrier) :
    T.shahidiTargetSwapFunction hm hn s π₁ π₂ f ((g : GeneralLinear (n + m) F.Carrier) * x) =
      twist (T.parabolicHalfModulus (twoBlocks n m hn hm))
        (((twoBlocks n m hn hm).blockTensor (T.shahidiTwistedPair (-s) π₂ π₁)).comp
          ((twoBlocks n m hn hm).leviProjection F.Carrier)) g
        (T.shahidiTargetSwapFunction hm hn s π₁ π₂ f x) := by
  rw [T.shahidiSwapInducing_apply]
  unfold shahidiTargetSwapFunction
  rw [map_mul, T.shahidiTarget_covariant_swapRank]

/-- The transported function has an open right stabilizer: the preimage under `swapRank`
of one for `f`. -/
theorem shahidiTargetSwapFunction_stabilizer (f : T.ShahidiTargetSpace hm hn s π₁ π₂) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (n + m)
    ∃ K : OpenSubgroup (GeneralLinear (n + m) F.Carrier),
      ∀ (k : K) (x : GeneralLinear (n + m) F.Carrier),
        T.shahidiTargetSwapFunction hm hn s π₁ π₂ f (x * (k : GeneralLinear (n + m) F.Carrier)) =
          T.shahidiTargetSwapFunction hm hn s π₁ π₂ f x := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n + m)
  let := T.generalLinearTopologicalGroup (m + n)
  obtain ⟨K, hK⟩ := f.property
  refine ⟨K.comap (swapRank m n F.Carrier).toMonoidHom
    (reindexContinuous (R := F.Carrier) (finCongr (Nat.add_comm n m))).continuous, ?_⟩
  intro k x
  have h := congrArg (fun φ => φ.1 (swapRank m n F.Carrier x))
    (hK ⟨swapRank m n F.Carrier k, k.2⟩)
  unfold shahidiTargetSwapFunction
  rw [map_mul]
  exact h

/-- Precomposition with `swapRank m n`, from `I(-s, π₂ ⊗ π₁)` on `GL_(m+n)(F)` to the source
induction `I(-s, π₂ ⊗ π₁)` of the exchanged pair on `GL_(n+m)(F)`. -/
def shahidiTargetSwap :
    T.ShahidiTargetSpace hm hn s π₁ π₂ →ₗ[ℂ] T.ShahidiSourceSpace hn hm (-s) π₂ π₁ where
  toFun f :=
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (n + m)
    Induction.smoothFunctionOf _ _ (T.shahidiTargetSwapFunction hm hn s π₁ π₂ f)
      (T.shahidiTargetSwapFunction_covariant hm hn s π₁ π₂ f)
      (T.shahidiTargetSwapFunction_stabilizer hm hn s π₁ π₂ f).choose
      (T.shahidiTargetSwapFunction_stabilizer hm hn s π₁ π₂ f).choose_spec
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rfl

/-- Evaluation of the transported vector. -/
theorem shahidiTargetSwap_eval (f : T.ShahidiTargetSpace hm hn s π₁ π₂)
    (x : GeneralLinear (n + m) F.Carrier) :
    T.shahidiSourceEval hn hm (-s) π₂ π₁ (T.shahidiTargetSwap hm hn s π₁ π₂ f) x =
      T.shahidiTargetEval hm hn s π₁ π₂ f (swapRank m n F.Carrier x) :=
  rfl

/-- The transport intertwines the action of `swapRank g` on the target with the action of
`g` on the source of the exchanged pair. -/
theorem shahidiTargetSwap_equivariant (g : GeneralLinear (n + m) F.Carrier)
    (f : T.ShahidiTargetSpace hm hn s π₁ π₂) :
    T.shahidiTargetSwap hm hn s π₁ π₂ (T.shahidiTarget hm hn s π₁ π₂ (swapRank m n F.Carrier g) f) =
      T.shahidiSource hn hm (-s) π₂ π₁ g (T.shahidiTargetSwap hm hn s π₁ π₂ f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change T.shahidiTargetEval hm hn s π₁ π₂ f
      (swapRank m n F.Carrier x * swapRank m n F.Carrier g) =
    T.shahidiTargetEval hm hn s π₁ π₂ f (swapRank m n F.Carrier (x * g))
  rw [map_mul]

/-- The transport is injective. -/
theorem shahidiTargetSwap_injective :
    Function.Injective (T.shahidiTargetSwap hm hn s π₁ π₂) := by
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  funext y
  have h := congrArg (fun φ => T.shahidiSourceEval hn hm (-s) π₂ π₁ φ
    ((swapRank m n F.Carrier).symm y)) hfg
  simp only [shahidiTargetSwap_eval, MulEquiv.apply_symm_apply] at h
  exact h

end Langlands.PadicField.TopologicalData
