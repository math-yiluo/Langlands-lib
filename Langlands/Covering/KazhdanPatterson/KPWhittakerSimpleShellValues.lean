import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTranspose

/-! # Values of the shell integrals of a simple intertwiner -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped NNReal ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section ResidueCharacter

/-- If `x, y ∈ 𝒪` have the same residue and `ord y = 0`, then `ord (x y⁻¹ - 1) ≥ 1`. -/
theorem le_ord_mul_inv_sub_one_of_residue_eq {x y : 𝒪[F]}
    (h : IsLocalRing.residue 𝒪[F] x = IsLocalRing.residue 𝒪[F] y)
    (hy : FML.ord F (y : F) = 0) :
    ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((x : F) * (y : F)⁻¹ - 1) := by
  have hy0 : (y : F) ≠ 0 := fun h0 => by
    rw [h0, FML.ord_zero] at hy
    exact WithTop.top_ne_coe hy
  have hxy := residue_eq_residue_iff.mp h
  have heq : (x : F) * (y : F)⁻¹ - 1 = ((x : F) - y) * (y : F)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hy0]
  have hinv : FML.ord F ((y : F)⁻¹) = ((-0 : ℤ) : WithTop ℤ) := ord_inv_of_eq (k := 0) hy
  have h1 := le_ord_mul hxy (le_of_eq hinv.symm)
  have e : (1 + -0 : ℤ) = 1 := by norm_num
  rw [e] at h1
  rw [heq]
  exact h1

/-- The unit of `F` given by the chosen lift `residueLift a` of a nonzero residue `a`. -/
def residueLiftUnit (a : 𝓀[F]ˣ) : Fˣ :=
  Units.mk0 (residueLift (a : 𝓀[F])) (residueLift_ne_zero a.ne_zero)

theorem residueLiftUnit_val (a : 𝓀[F]ˣ) :
    ((residueLiftUnit a : Fˣ) : F) = residueLift (a : 𝓀[F]) :=
  Units.val_mk0 _

theorem le_ord_residueLiftUnit_one_sub_one :
    ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F (((residueLiftUnit (1 : 𝓀[F]ˣ) : Fˣ) : F) - 1) := by
  have h := le_ord_mul_inv_sub_one_of_residue_eq (x := ⟨residueLift (1 : 𝓀[F]), residueLift_mem _⟩)
    (y := 1) (by rw [residue_residueLift, map_one]) (by simp)
  rw [OneMemClass.coe_one, inv_one, mul_one] at h
  rw [residueLiftUnit_val]
  exact h

theorem le_ord_residueLiftUnit_mul_sub_one (a b : 𝓀[F]ˣ) :
    ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F
      (((residueLiftUnit (a * b) * (residueLiftUnit a * residueLiftUnit b)⁻¹ : Fˣ) : F) - 1) := by
  have hab : residueLift (a : 𝓀[F]) * residueLift (b : 𝓀[F]) ∈ 𝒪[F] :=
    mul_mem (residueLift_mem _) (residueLift_mem _)
  have hord : FML.ord F (residueLift (a : 𝓀[F]) * residueLift (b : 𝓀[F])) = 0 := by
    rw [FML.ord_mul, ord_residueLift_of_ne_zero a.ne_zero, ord_residueLift_of_ne_zero b.ne_zero,
      add_zero]
  have hres : IsLocalRing.residue 𝒪[F] ⟨residueLift ((a * b : 𝓀[F]ˣ) : 𝓀[F]), residueLift_mem _⟩ =
      IsLocalRing.residue 𝒪[F] ⟨_, hab⟩ := by
    have hm : (⟨_, hab⟩ : 𝒪[F]) = ⟨residueLift (a : 𝓀[F]), residueLift_mem _⟩ *
        ⟨residueLift (b : 𝓀[F]), residueLift_mem _⟩ := rfl
    rw [hm, map_mul, residue_residueLift, residue_residueLift, residue_residueLift, Units.val_mul]
  have h := le_ord_mul_inv_sub_one_of_residue_eq hres hord
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul, residueLiftUnit_val,
    residueLiftUnit_val, residueLiftUnit_val]
  exact h

/-- The multiplicative character of the residue field induced by a character `ξ` of `Fˣ` that is
trivial on the principal units `u` with `ord (u - 1) ≥ 1`: on `𝓀ˣ` it is `a ↦ ξ(ã)` for the chosen
lift `ã = residueLift a`, which is a unit of the valuation ring. -/
def residueMulChar (ξ : Fˣ →* ℂˣ)
    (hξ : ∀ u : Fˣ, ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((u : F) - 1) → ξ u = 1) :
    MulChar 𝓀[F] ℂ :=
  MulChar.ofUnitHom
    { toFun := fun a => ξ (residueLiftUnit a)
      map_one' := hξ _ le_ord_residueLiftUnit_one_sub_one
      map_mul' := fun a b => by
        calc ξ (residueLiftUnit (a * b))
            = ξ (residueLiftUnit (a * b) * (residueLiftUnit a * residueLiftUnit b)⁻¹ *
                (residueLiftUnit a * residueLiftUnit b)) := by rw [inv_mul_cancel_right]
          _ = ξ (residueLiftUnit a * residueLiftUnit b) := by
              rw [map_mul, hξ _ (le_ord_residueLiftUnit_mul_sub_one a b), one_mul]
          _ = ξ (residueLiftUnit a) * ξ (residueLiftUnit b) := map_mul _ _ _ }

theorem residueMulChar_apply (ξ : Fˣ →* ℂˣ)
    (hξ : ∀ u : Fˣ, ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((u : F) - 1) → ξ u = 1) (a : 𝓀[F]ˣ) :
    residueMulChar ξ hξ (a : 𝓀[F]) = ((ξ (residueLiftUnit a) : ℂˣ) : ℂ) :=
  MulChar.ofUnitHom_coe _ a

/-- If `f (t u) = ξ(u) f(t)` for every unit `u` of the valuation ring, then
`f (t ã) = χ(a) f(t)` for the residual character `χ = residueMulChar ξ hξ`. -/
theorem apply_mul_residueLift_eq_residueMulChar {f : F → ℂ} {t : F} (ξ : Fˣ →* ℂˣ)
    (hξ : ∀ u : Fˣ, ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F ((u : F) - 1) → ξ u = 1)
    (hf : ∀ u : Fˣ, FML.ord F (u : F) = 0 → f (t * (u : F)) = (ξ u : ℂ) * f t) (a : 𝓀[F]ˣ) :
    f (t * residueLift (a : 𝓀[F])) = residueMulChar ξ hξ (a : 𝓀[F]) * f t := by
  have h := hf (residueLiftUnit a) (by rw [residueLiftUnit_val]; exact ord_residueLift_of_ne_zero a.ne_zero)
  rw [residueLiftUnit_val] at h
  rw [residueMulChar_apply, h]

end ResidueCharacter

section Gauss

/-- A Gauss sum of the residue field with the residual character of an additive character of
conductor the valuation ring is nonzero. It is `-1` for the trivial multiplicative character
(`gaussSum_one_left`); for a nontrivial one, its product with a conjugate Gauss sum is the
cardinality of the residue field (`gaussSum_ne_zero_of_nontrivial`). -/
theorem gaussSum_residueAddChar_ne_zero [Fintype 𝓀[F]] (ψ : AddChar F ℂ)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ y ≠ 1) (χ : MulChar 𝓀[F] ℂ) :
    gaussSum χ (residueAddChar ψ hψ0) ≠ 0 := by
  have hψ1 : residueAddChar ψ hψ0 ≠ 1 := residueAddChar_ne_one ψ hψ0 hy hψy
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_left hψ1]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hχ
      (AddChar.IsPrimitive.of_ne_one hψ1)

end Gauss

variable {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

variable (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

section UnitLaw

set_option maxHeartbeats 1000000 in
/-- **Unit law of the shell function on a joint eigenvector.** If `x` has coordinates `u` in the
first position of the simple root, `ρ(x) v = α v` with `α ≠ 0` and `ρ(g⁻¹ x g) v = β v`, then
`Φ(u t) = |u|⁻¹ α⁻¹ β ε(H(-t⁻¹, u))⁻¹ Φ(t)`. -/
theorem kpSimpleShellUnits_mul_of_eigen (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (b : T̃)
    (v : P.torusRepresentation.obj.obj) {α β : ℂ} (hα0 : α ≠ 0)
    (hα : letI := D.topology; P.torusRepresentation.obj.representation x v = α • v)
    (hβ : letI := D.topology;
      P.torusRepresentation.obj.representation (torusPermutationConj σ hg x) v = β • v)
    (t : Fˣ) :
    kpSimpleShellUnits hn P i hg b v (u * t) =
      ((((LocalFieldData.ofInstances F).normalizedAbsUnits u⁻¹ : ℝ≥0) : ℝ) : ℂ) *
        (α⁻¹ * β * ((ε.val (H (-t⁻¹) u) : ℂ))⁻¹) * kpSimpleShellUnits hn P i hg b v t := by
  let : TopologicalSpace σ.Extension := D.topology
  let N := (LocalFieldData.ofInstances F).normalizedAbsUnits
  let ev := P.torusEvaluation (torusPermutationConj σ hg b)
  let ρ := P.torusRepresentation.obj.representation
  let κ : ℂ := α⁻¹ * β * ((ε.val (H (-t⁻¹) u) : ℂ))⁻¹
  have h1 : kpSimpleShellUnits hn P i hg b v (u * t) =
      (((N (u * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg (u * t)) v) :=
    kpSimpleShellUnits_eq hn P i hg b (u * t) v
  have h2 : kpSimpleShellUnits hn P i hg b v t =
      (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) * ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    kpSimpleShellUnits_eq hn P i hg b t v
  have hunit : ρ (kpSimpleGaussTorus hn i hg (u * t)) v = κ • ρ (kpSimpleGaussTorus hn i hg t) v :=
    KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_mul_left hn P hg H c hσ hskew hx
      t v hα0 hα hβ
  have h3 : ev (ρ (kpSimpleGaussTorus hn i hg (u * t)) v) =
      κ * ev (ρ (kpSimpleGaussTorus hn i hg t) v) :=
    (congrArg ev hunit).trans (torusEvaluation_smul P _ _ _)
  have h4 : (((N (u * t)⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      (((N u⁻¹ : ℝ≥0) : ℝ) : ℂ) * (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) := by
    rw [mul_inv, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
  rw [h1, h2, h3, h4]
  ring

set_option maxHeartbeats 1000000 in
/-- **Unit law of the shell function on `F`.** Under the hypotheses of
`kpSimpleShellUnits_mul_of_eigen`, for `t ≠ 0`,
`Φ(t u) = |u|⁻¹ α⁻¹ β ε(H(-t⁻¹, u))⁻¹ Φ(t)`. -/
theorem kpSimpleShellFunction_mul_of_eigen (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) {x : T̃} {u : Fˣ}
    (hx : torusUnits σ x = Pi.mulSingle i.castSucc u) (b : T̃)
    (v : P.torusRepresentation.obj.obj) {α β : ℂ} (hα0 : α ≠ 0)
    (hα : letI := D.topology; P.torusRepresentation.obj.representation x v = α • v)
    (hβ : letI := D.topology;
      P.torusRepresentation.obj.representation (torusPermutationConj σ hg x) v = β • v)
    {t : F} (ht : t ≠ 0) :
    kpSimpleShellFunction hn P i hg b v (t * (u : F)) =
      ((BaseChange.residueAbsoluteNNReal F (u : F) : ℝ) : ℂ)⁻¹ *
        (α⁻¹ * β * ((ε.val (H (-(Units.mk0 t ht)⁻¹) u) : ℂ))⁻¹) *
          kpSimpleShellFunction hn P i hg b v t := by
  let tu := Units.mk0 t ht
  have h1 : t * (u : F) = ((u * tu : Fˣ) : F) := by
    rw [Units.val_mul, Units.val_mk0, mul_comm]
  have h2 : kpSimpleShellFunction hn P i hg b v t = kpSimpleShellUnits hn P i hg b v tu :=
    kpSimpleShellFunction_units hn P i hg b v tu
  have hN : ((((LocalFieldData.ofInstances F).normalizedAbsUnits u⁻¹ : ℝ≥0) : ℝ) : ℂ) =
      ((BaseChange.residueAbsoluteNNReal F (u : F) : ℝ) : ℂ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, normalizedAbsUnits_val, NNReal.coe_inv,
      Complex.ofReal_inv]
  rw [h1, kpSimpleShellFunction_units, h2,
    kpSimpleShellUnits_mul_of_eigen hn P i hg H c hσ hskew hx b v hα0 hα hβ tu, hN]

end UnitLaw

section ShellValues

variable (ψ : UnitaryAdditiveCharacter F)

/-- The shell function is invariant under the translations by the lattice of order `k + 1` on
the shell of order `k`: `t + y = (1 + y t⁻¹) t` with `ord (y t⁻¹) ≥ 1`. -/
theorem kpSimpleShellFunction_add_of_mem_ordShell (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (b : T̃) (v : P.torusRepresentation.obj.obj) {k : ℤ} {t : F} (ht : t ∈ ordShell k) {y : F}
    (hy : ((k + 1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) :
    kpSimpleShellFunction hn P i hg b v (t + y) = kpSimpleShellFunction hn P i hg b v t := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ordShell ht
  have htk : FML.ord F t = ((k : ℤ) : WithTop ℤ) := ht
  have hx : ((k + 1 + -k : ℤ) : WithTop ℤ) ≤ FML.ord F (y * t⁻¹) :=
    le_ord_mul hy (le_of_eq (ord_inv_of_eq htk).symm)
  have hk : (k + 1 + -k : ℤ) = 1 := by omega
  rw [hk] at hx
  have heq : t + y = (1 + y * t⁻¹) * t := by
    rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
  rw [heq]
  exact kpSimpleShellFunction_one_add_mul hn P i hg H c hA hσ hn1 hχ1 b v hx ht0

set_option maxHeartbeats 1000000 in
/-- **The shell of order `1` is a Gauss sum.** If the shell function satisfies
`Φ(ϖ ã) = χ(a) Φ(ϖ)` for a multiplicative character `χ` of the residue field (`ã` the chosen
lift of `a`), then the shell integral of order `1` is
`vol(𝔭²) g(χ⁻¹, ψ_𝓀) Φ(ϖ)`, with `ψ_𝓀(a) = ψ(ϖ⁻¹ ã)` the residual character of `ψ`. -/
theorem kpSimpleShellIntegral_one_eq_gaussSum [Fintype 𝓀[F]] (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    (χ : MulChar 𝓀[F] ℂ)
    (hχ : ∀ a : 𝓀[F]ˣ, kpSimpleShellFunction hn P i hg b v
        (LocalField.uniformizer F * residueLift (a : 𝓀[F])) =
      χ a * kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F)) :
    letI : MeasurableSpace F := borel F
    kpSimpleShellIntegral hn P ψ i hg μF b v 1 = μF.real (FML.lattice F 2 : Set F) •
      (gaussSum χ⁻¹ (residueAddChar ψ.complex hψ0) *
        kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F)) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  exact setIntegral_ordShell_one_eq_gaussSum ψ.complex hψ0 μF _
    (fun t ht y hy => kpSimpleShellFunction_add_of_mem_ordShell hn P i hg H c hA hσ hn1 hχ1 b v
      (k := 1) ht hy) χ hχ

set_option maxHeartbeats 1000000 in
/-- **The shells of order `k ≤ 0` are character sums.** If `Φ(ϖ^k ã) = χ(a) Φ(ϖ^k)` for a
multiplicative character `χ` of the residue field, the shell integral of order `k ≤ 0` is
`vol(𝔭^{k+1}) (∑ₐ χ(a)) Φ(ϖ^k)`. -/
theorem kpSimpleShellIntegral_of_nonpos [Fintype 𝓀[F]] (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    {k : ℤ} (hk : k ≤ 0) (χ : MulChar 𝓀[F] ℂ)
    (hχ : ∀ a : 𝓀[F]ˣ, kpSimpleShellFunction hn P i hg b v
        (LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F])) =
      χ a * kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F ^ k)) :
    letI : MeasurableSpace F := borel F
    kpSimpleShellIntegral hn P ψ i hg μF b v k = μF.real (FML.lattice F (k + 1) : Set F) •
      ((∑ a, χ a) * kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F ^ k)) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  exact setIntegral_ordShell_of_nonpos ψ.complex hψ0 μF hk _
    (fun t ht y hy => kpSimpleShellFunction_add_of_mem_ordShell hn P i hg H c hA hσ hn1 hχ1 b v
      ht hy) χ hχ

set_option maxHeartbeats 1000000 in
/-- A shell of order `k ≤ 0` vanishes when the character `χ` of
`kpSimpleShellIntegral_of_nonpos` is nontrivial. -/
theorem kpSimpleShellIntegral_of_nonpos_eq_zero [Fintype 𝓀[F]] (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    {k : ℤ} (hk : k ≤ 0) {χ : MulChar 𝓀[F] ℂ} (hχne : χ ≠ 1)
    (hχ : ∀ a : 𝓀[F]ˣ, kpSimpleShellFunction hn P i hg b v
        (LocalField.uniformizer F ^ k * residueLift (a : 𝓀[F])) =
      χ a * kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F ^ k)) :
    kpSimpleShellIntegral hn P ψ i hg μF b v k = 0 := by
  rw [kpSimpleShellIntegral_of_nonpos hn P i hg ψ μF hμF H c hA hσ hn1 hχ1 hψ0 b v hk χ hχ,
    MulChar.sum_eq_zero_of_ne_one hχne, zero_mul, smul_zero]

end ShellValues

end Langlands.KazhdanPatterson
