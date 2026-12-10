import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.Instances.SplitRankOneLinearAlgebra
import Langlands.Representation.RealReductive.InducedTraceHolomorphyStatement

/-! # Split parts of corank at most one

The trace form is positive on `†`-fixed vectors. If the split part `𝔞` of a parabolic pair
exceeds the central split Lie algebra `𝔞_G` by at most one dimension, then the vectors of `𝔞`
orthogonal to `𝔞_G` are either zero or the multiples of one vector `H₁`, with a real coordinate
functional `u` that vanishes on `𝔞_G`. For the Harris similitude group every commuting subspace
of `𝔭` exceeds `𝔞_G` by at most one dimension.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

section General

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trace form is positive on nonzero `†`-fixed vectors, by positivity of `†`. -/
theorem RealReductiveGroup.traceForm_self_pos (R : RealReductiveGroup 𝔸 G) {X : 𝔸}
    (hX : R.dagger X = X) (h0 : X ≠ 0) : 0 < traceForm X X := by
  have h := R.dagger_isPositive X h0
  rw [hX] at h
  exact h

variable {R : RealReductiveGroup 𝔸 G}

/-- The linear functional `H ↦ traceForm H Y` on the split part. -/
noncomputable def ParabolicPair.traceFormDual (P : ParabolicPair R) (Y : 𝔸) :
    Module.Dual ℝ P.splitPart :=
  (LinearMap.trace ℝ 𝔸).comp
    ((Algebra.lmul ℝ 𝔸).toLinearMap.comp ((LinearMap.mulRight ℝ Y).comp P.splitPart.subtype))

theorem ParabolicPair.traceFormDual_apply (P : ParabolicPair R) (Y : 𝔸) (H : P.splitPart) :
    P.traceFormDual Y H = traceForm (H : 𝔸) Y :=
  rfl

/-- If the split part exceeds the central split Lie algebra by at most one dimension, its
vectors orthogonal to the central split Lie algebra for the trace form are either all zero, or
the multiples `u H • H₁` of one such vector `H₁`, for a real functional `u` with `u H₁ = 1`
that vanishes on the central split Lie algebra. -/
theorem ParabolicPair.orthogonal_eq_zero_or_line (P : ParabolicPair R)
    (hrank : Module.finrank ℝ P.splitPart ≤ Module.finrank ℝ R.lieSplitComponent + 1) :
    (∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → H = 0) ∨
    ∃ (u : Module.Dual ℝ P.splitPart) (H₁ : P.splitPart),
      (∀ X, u (P.centralSplitInclusion X) = 0) ∧ u H₁ = 1 ∧
      (∀ X : R.lieSplitComponent, traceForm (H₁ : 𝔸) (X.val : 𝔸) = 0) ∧
      ∀ H : P.splitPart,
        (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → H = u H • H₁ := by
  classical
  by_cases hW : ∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → H = 0
  · exact Or.inl hW
  push Not at hW
  obtain ⟨H₁, hH₁, hne⟩ := hW
  right
  let ι := P.centralSplitInclusion
  have hιval (X : R.lieSplitComponent) : ((ι X : P.splitPart) : 𝔸) = (X.val : 𝔸) := rfl
  have hcomm (X : R.lieSplitComponent) (H : P.splitPart) :
      (X.val : 𝔸) * H = H * X.val :=
    (R.mem_lieSplitComponent_iff_commute.mp X.2).2 ⟨H, P.splitPart_le H.2⟩
  have hsymm (X : R.lieSplitComponent) (H : P.splitPart) :
      traceForm (H : 𝔸) (X.val : 𝔸) = traceForm (X.val : 𝔸) (H : 𝔸) := by
    unfold traceForm
    rw [hcomm]
  have hpos (H : P.splitPart) (h : H ≠ 0) : 0 < traceForm (H : 𝔸) H :=
    R.traceForm_self_pos (P.dagger_eq H H.2) (fun h0 => h (Subtype.ext h0))
  have hinj : Function.Injective ι := by
    intro X Y h
    have h' : ((ι X : P.splitPart) : 𝔸) = ((ι Y : P.splitPart) : 𝔸) := congrArg Subtype.val h
    rw [hιval, hιval] at h'
    exact Subtype.val_injective (Subtype.val_injective h')
  have hX0 (X : R.lieSplitComponent)
      (h : traceForm ((ι X : P.splitPart) : 𝔸) (X.val : 𝔸) = 0) : X = 0 := by
    by_contra hX
    have hιX : ι X ≠ 0 := fun h0 => hX (hinj (h0.trans (map_zero ι).symm))
    exact (hpos _ hιX).ne' (by rw [hιval]; rw [hιval] at h; exact h)
  have hc : 0 < traceForm (H₁ : 𝔸) H₁ := hpos H₁ hne
  let u : Module.Dual ℝ P.splitPart := (traceForm (H₁ : 𝔸) H₁)⁻¹ • P.traceFormDual H₁
  have hu (H : P.splitPart) : u H = (traceForm (H₁ : 𝔸) H₁)⁻¹ * traceForm (H : 𝔸) H₁ := rfl
  have hu1 : u H₁ = 1 := by rw [hu]; exact inv_mul_cancel₀ hc.ne'
  have hlin (Y : 𝔸) (H H' : P.splitPart) (a : ℝ) :
      traceForm ((H + a • H' : P.splitPart) : 𝔸) Y =
        traceForm (H : 𝔸) Y + a * traceForm (H' : 𝔸) Y := by
    change P.traceFormDual Y (H + a • H') = P.traceFormDual Y H + a * P.traceFormDual Y H'
    rw [map_add, map_smul, smul_eq_mul]
  refine ⟨u, H₁, fun X => ?_, hu1, hH₁, fun H hH => ?_⟩
  · rw [hu, hιval, ← hsymm X H₁, hH₁ X, mul_zero]
  have hdisj : LinearMap.range ι ⊓ Submodule.span ℝ {H₁} = ⊥ := by
    rw [eq_bot_iff]
    rintro H ⟨⟨X, rfl⟩, hspan⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hspan
    have h0 : traceForm ((ι X : P.splitPart) : 𝔸) (X.val : 𝔸) = 0 := by
      have := hlin (X.val : 𝔸) 0 H₁ a
      rw [zero_add, ha] at this
      rw [this, hH₁ X, mul_zero]
      change traceForm 0 _ + 0 = 0
      simp [traceForm]
    rw [hX0 X h0, map_zero]
    exact Submodule.zero_mem _
  have hV : LinearMap.range ι ⊔ Submodule.span ℝ {H₁} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ι)
      (Submodule.span ℝ {H₁})
    rw [hdisj, finrank_bot, LinearMap.finrank_range_of_inj hinj, finrank_span_singleton hne]
      at h1
    have h2 := Submodule.finrank_le (LinearMap.range ι ⊔ Submodule.span ℝ {H₁})
    omega
  have hHV : H ∈ LinearMap.range ι ⊔ Submodule.span ℝ {H₁} := hV ▸ Submodule.mem_top
  obtain ⟨y, ⟨X, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp hHV
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hXW : traceForm ((ι X : P.splitPart) : 𝔸) (X.val : 𝔸) = 0 := by
    have h := hH X
    rw [← hyz, hlin, hH₁ X, mul_zero, add_zero] at h
    exact h
  have hX : X = 0 := hX0 X hXW
  subst hX
  rw [map_zero, zero_add] at hyz
  subst hyz
  rw [map_smul, hu1, smul_eq_mul, mul_one]

/-- **The line through a parameter in the direction `u`.** Let `u` vanish on the central split
Lie algebra, with `u H₁ = 1`, and let every vector of the split part orthogonal to the central
split Lie algebra be the multiple `u H • H₁`. Write `ν₀ := ν - ν(H₁) • u`. Then
`ν = ν₀ + ν(H₁) • u`, the parameter `ν₀` agrees with `ν` on the central split Lie algebra and
vanishes at `H₁`, and on the orthogonal vectors `H` the parameter `ν₀ + s • u` takes the value
`u(H) s`; in particular its real part vanishes there for imaginary `s`. -/
theorem ParabolicPair.line_apply_of_orthogonal (P : ParabolicPair R)
    (u : Module.Dual ℝ P.splitPart) (H₁ : P.splitPart)
    (hu : ∀ X, u (P.centralSplitInclusion X) = 0) (hH₁ : u H₁ = 1)
    (hline : ∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → H = u H • H₁)
    (ν : P.ComplexDual) :
    ν = (ν - ν H₁ • ComplexDual.ofReal (P := P) u) + ν H₁ • ComplexDual.ofReal (P := P) u ∧
      (∀ X, (ν - ν H₁ • ComplexDual.ofReal (P := P) u) (P.centralSplitInclusion X) =
        ν (P.centralSplitInclusion X)) ∧
      (ν - ν H₁ • ComplexDual.ofReal (P := P) u) H₁ = 0 ∧
      (∀ (s : ℂ) (H : P.splitPart),
        (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) →
        ((ν - ν H₁ • ComplexDual.ofReal (P := P) u) + s • ComplexDual.ofReal (P := P) u) H = (u H : ℂ) * s) ∧
      ∀ (t : ℝ) (H : P.splitPart),
        (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) →
        (((ν - ν H₁ • ComplexDual.ofReal (P := P) u) + ((t : ℂ) * Complex.I) • ComplexDual.ofReal (P := P) u)
          H).re = 0 := by
  have happ : ∀ (s : ℂ) (H : P.splitPart),
      ((ν - ν H₁ • ComplexDual.ofReal (P := P) u) + s • ComplexDual.ofReal (P := P) u) H =
        ν H - ν H₁ * (u H : ℂ) + s * (u H : ℂ) := fun s H => rfl
  have h0 : (ν - ν H₁ • ComplexDual.ofReal (P := P) u) H₁ = 0 := by
    change ν H₁ - ν H₁ * (u H₁ : ℂ) = 0
    rw [hH₁, Complex.ofReal_one, mul_one, sub_self]
  have horth : ∀ (s : ℂ) (H : P.splitPart),
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) →
      ((ν - ν H₁ • ComplexDual.ofReal (P := P) u) + s • ComplexDual.ofReal (P := P) u) H = (u H : ℂ) * s := by
    intro s H hH
    rw [happ]
    have hH' := hline H hH
    have hν : ν H = (u H : ℂ) * ν H₁ := by
      conv_lhs => rw [hH']
      rw [map_smul, Complex.real_smul]
    rw [hν]
    ring
  refine ⟨(sub_add_cancel _ _).symm, fun X => ?_, h0, horth, fun t H hH => ?_⟩
  · change ν _ - ν H₁ * (u _ : ℂ) = ν _
    rw [hu X, Complex.ofReal_zero, mul_zero, sub_zero]
  · rw [horth _ H hH]
    simp

end General

end Langlands.RealReductive

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura SimilitudeAmbient
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- A subspace of `𝔭` whose elements commute exceeds the central split Lie algebra of the
Harris similitude group by at most one dimension. The proof is the one of
`harrisSimilitudeSplitRankOne`, which uses of the θ-stable Cartan subalgebra only that its
part in `𝔭` is a commuting subspace of `𝔭`. -/
theorem harrisSimilitude_finrank_sub_le_one_of_commute :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (S : Submodule ℝ (harrisSimilitude D C).lieAlgebra),
      S ≤ (harrisSimilitude D C).pSpace →
      (∀ X ∈ S, ∀ Y ∈ S, Commute (X : SimilitudeAmbient A) (Y : SimilitudeAmbient A)) →
      Module.finrank ℝ S - Module.finrank ℝ (harrisSimilitude D C).lieSplitComponent ≤ 1 := by
  classical
  let _ : Module.Finite ℚ A := D.finite_rat
  intro S hS hcomm
  let R := harrisSimilitude D C
  let e := C.realMatrixEquiv D.totallyRealBasis
  let centered : SimilitudeAmbient A →ₗ[ℝ] ℝ ⊗[ℚ] A :=
    fst.toLinearMap - (1 / 2 : ℝ) • ((Algebra.linearMap ℝ _).comp snd.toLinearMap)
  have hc (X : SimilitudeAmbient A) :
      centered X = fst X - algebraMap ℝ _ (snd X / 2) := by
    change fst X - (1 / 2 : ℝ) • algebraMap ℝ _ (snd X) = _
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul]
    rw [one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv]
  let f : S →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.proj C.distinguished).comp
      (e.toLinearMap.comp (centered.comp (R.lieAlgebra.toSubmodule.subtype.comp S.subtype)))
  have hmatrix (X : S) (τ : E →+* ℝ) :
      let Y := e (centered (X.1 : SimilitudeAmbient A)) τ
      let J := signatureMatrix n (if τ = C.distinguished then n - 1 else n)
      Y.IsHermitian ∧ Y + J * Y * J = 0 := by
    let x := fst (X.1 : SimilitudeAmbient A)
    let r := snd (X.1 : SimilitudeAmbient A)
    let σ := D.rationalInvolution.baseChange ℝ
    let Y := e (centered (X.1 : SimilitudeAmbient A))
    have ht : x + σ x = algebraMap ℝ (ℝ ⊗[ℚ] A) r :=
      (Bridge.mem_similitudeReal_lieAlgebra_iff D.rationalInvolution
        (D.realPositiveKottwitzHom C)).mp X.1.2
    have hskew : centered (X.1 : SimilitudeAmbient A) +
        σ (centered (X.1 : SimilitudeAmbient A)) = 0 := by
      rw [hc, map_sub, AlgebraInvolution.apply_algebraMap]
      change x - algebraMap ℝ _ (r / 2) + (σ x - algebraMap ℝ _ (r / 2)) = 0
      rw [sub_add_sub_comm, ht, ← map_add, show r / 2 + r / 2 = r by ring, sub_self]
    have hdag := congrArg (fst (A := A)) (R.mem_pSpace.mp (hS X.2))
    change (D.realPositiveKottwitzHom C).val.twist x = x at hdag
    rw [D.realPositiveKottwitzHom_val, AlgebraInvolution.ComplexHom.twist_conj] at hdag
    have hx : star (e x) = e x := by
      calc
        star (e x) = e ((D.realComplexHom C).twist x) :=
          (C.realComplexHom_twist_matrix D.totallyRealBasis x).symm
        _ = e x := congrArg e hdag
    have hY : star Y = Y := by
      change star (e (centered (X.1 : SimilitudeAmbient A))) = _
      simp only [Y, hc, map_sub, AlgEquiv.commutes, star_sub, ← algebraMap_star_comm,
        star_trivial, show fst (X.1 : SimilitudeAmbient A) = x from rfl, hx]
    have hYτ : (Y τ).IsHermitian := congrFun hY τ
    have he := congrArg e hskew
    rw [map_add, map_zero] at he
    change Y + C.realMatrixEquiv D.totallyRealBasis
      (D.toSecondKindInvolution.rationalInvolution.baseChange ℝ
        (centered (X.1 : SimilitudeAmbient A))) = 0 at he
    rw [C.realMatrixEquiv_involution] at he
    have hτ := congrFun he τ
    let J := signatureMatrix n (if τ = C.distinguished then n - 1 else n)
    change Y τ + J * star (Y τ) * J = 0 at hτ
    rw [show star (Y τ) = Y τ from hYτ] at hτ
    exact ⟨hYτ, hτ⟩
  have hrange : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    have hn := C.rank_gt_one
    apply finrank_le_one_of_commuting_signature (p := n - 1) (Or.inr (by omega))
    · rintro _ ⟨X, rfl⟩
      rw [show f X = e (centered (X.1 : SimilitudeAmbient A)) C.distinguished from rfl]
      simpa only [ite_eq_left rfl, ite_true] using hmatrix X C.distinguished
    · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      have hXY := (hcomm X.1 X.2 Y.1 Y.2).map (fst (A := A))
      have hcent : Commute (centered (X.1 : SimilitudeAmbient A))
          (centered (Y.1 : SimilitudeAmbient A)) := by
        rw [hc, hc]
        exact (hXY.sub_right (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _)
      exact congrFun (hcent.map e).eq C.distinguished
  have hker (X : S) (hX : X ∈ LinearMap.ker f) : X.1 ∈ R.lieSplitComponent := by
    have he : e (centered (X.1 : SimilitudeAmbient A)) = 0 := by
      funext τ
      by_cases hτ : τ = C.distinguished
      · subst τ
        exact LinearMap.mem_ker.mp hX
      · have ht := (hmatrix X τ).2
        simp only [ite_eq_right hτ] at ht
        exact matrix_eq_zero_of_definite_signature (Or.inr le_rfl) ht
    have hz : centered (X.1 : SimilitudeAmbient A) = 0 :=
      e.injective (he.trans e.map_zero.symm)
    have hx := sub_eq_zero.mp ((hc _).symm.trans hz)
    refine R.mem_lieSplitComponent_iff_commute.mpr ⟨R.mem_pSpace.mp (hS X.2), fun Y => ?_⟩
    apply SimilitudeAmbient.ext
    · simp only [map_mul, hx]
      exact Algebra.commutes _ _
    · exact mul_comm _ _
  let k : (LinearMap.ker f) →ₗ[ℝ] R.lieSplitComponent :=
    (S.subtype.comp (LinearMap.ker f).subtype).codRestrict R.lieSplitComponent
      (fun X => hker X.1 X.2)
  have hk : Function.Injective k := by
    intro X Y h
    have he := congrArg (fun Z : R.lieSplitComponent => (Z : R.lieAlgebra)) h
    exact Subtype.ext (Subtype.ext he)
  have hkerdim := LinearMap.finrank_le_finrank_of_injective hk
  have hrank := f.finrank_range_add_finrank_ker
  change Module.finrank ℝ S - Module.finrank ℝ R.lieSplitComponent ≤ 1
  omega

/-- The split part of every parabolic pair of the Harris similitude group exceeds the central
split Lie algebra by at most one dimension. -/
theorem harrisSimilitude_finrank_splitPart_le :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ P : ParabolicPair (harrisSimilitude D C),
      Module.finrank ℝ P.splitPart ≤
        Module.finrank ℝ (harrisSimilitude D C).lieSplitComponent + 1 := by
  let _ : Module.Finite ℚ A := D.finite_rat
  intro P
  let R := harrisSimilitude D C
  let S : Submodule ℝ R.lieAlgebra := P.splitPart.comap R.lieAlgebra.toSubmodule.subtype
  have hS : S ≤ R.pSpace := fun X hX => P.dagger_eq _ hX
  have hcomm : ∀ X ∈ S, ∀ Y ∈ S, Commute (X : SimilitudeAmbient A) (Y : SimilitudeAmbient A) :=
    fun X hX Y hY => P.commute _ hX _ hY
  have h := harrisSimilitude_finrank_sub_le_one_of_commute D C S hS hcomm
  have heq : Module.finrank ℝ S = Module.finrank ℝ P.splitPart :=
    (Submodule.comapSubtypeEquivOfLe P.splitPart_le).finrank_eq
  change Module.finrank ℝ S - Module.finrank ℝ R.lieSplitComponent ≤ 1 at h
  change Module.finrank ℝ P.splitPart ≤ Module.finrank ℝ R.lieSplitComponent + 1
  omega

end Langlands.RealReductive.Bridge
