import Langlands.Stabilization.Local.Archimedean.StarOperatorProof
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficientsProof
import Langlands.Stabilization.Local.Archimedean.HarishChandraLimitInvariance
import Langlands.Stabilization.Local.Archimedean.HarishChandraMapProof
import Langlands.Stabilization.Local.Archimedean.ArthurDecomposition
import Langlands.Stabilization.Local.Archimedean.ArthurCasimirProjection
import Langlands.Stabilization.Local.Archimedean.ArthurCasimirTwist

/-! # Conjugation by the torus

For `W ∈ 𝔥` the automorphism `τ(W)` (acting on `𝔤_χ` by `exp χ(W)`) conjugates the twist
`σ_X = τ(X) ∘ σ₀` into `σ_{X + W - σ₀ W}`. Its extension `τ̃(W)` to `U(𝔤)` intertwines the
corresponding Harish-Chandra maps and leaves Arthur's constants `c^G_M` unchanged. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra TensorProduct Langlands.GMFamily

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Weights

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

theorem mem_iSup_weightSpace (hC : IsSplitCartan H) (x : L) :
    x ∈ ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) := by
  rw [iSup_weightSpace_toSubmodule_eq_top hC]
  exact Submodule.mem_top

/-- Two linear maps on `𝔤` that agree on every nonzero weight space agree. -/
theorem linearMap_ext_weightSpace (hC : IsSplitCartan H) {M : Type*} [AddCommGroup M]
    [Module ℂ M] {f g : L →ₗ[ℂ] M}
    (h : ∀ χ : H → ℂ, weightSpace L χ ≠ ⊥ → ∀ x ∈ weightSpace L χ, f x = g x) : f = g := by
  ext x
  have hx := mem_iSup_weightSpace hC x
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    by_cases hχ : weightSpace L χ = ⊥
    · have hx' : x ∈ (⊥ : LieSubmodule ℂ H L) := hχ ▸ hx
      rw [(LieSubmodule.mem_bot x).mp hx', map_zero, map_zero]
    · exact h χ hχ x hx
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

end Weights

section Torus

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)

include hτ hC in
/-- `τ(A) τ(B) = τ(A + B)`. -/
theorem torus_mul (A B : H) (x : L) : τ A (τ B x) = τ (A + B) x := by
  have key := linearMap_ext_weightSpace hC (f := ((τ B).trans (τ A)).toLieHom.toLinearMap)
    (g := (τ (A + B)).toLieHom.toLinearMap) (fun χ hχ y hy => by
      change τ A (τ B y) = τ (A + B) y
      rw [hτ B χ y hy, map_smul, hτ A χ y hy, hτ (A + B) χ y hy, smul_smul,
        show χ (A + B) = χ A + χ B from (weightForm hχ).map_add A B, Complex.exp_add, mul_comm])
  exact LinearMap.congr_fun key x

include hτ hC in
theorem torus_zero (x : L) : τ 0 x = x := by
  have key := linearMap_ext_weightSpace hC (f := (τ 0).toLieHom.toLinearMap)
    (g := LinearMap.id) (fun χ hχ y hy => by
      change τ 0 y = y
      rw [hτ 0 χ y hy, show χ 0 = 0 from (weightForm hχ).map_zero, Complex.exp_zero, one_smul])
  exact LinearMap.congr_fun key x

include hτ hC in
theorem torus_neg_apply (W : H) (x : L) : τ W (τ (-W) x) = x := by
  rw [torus_mul τ hτ hC, add_neg_cancel, torus_zero τ hτ hC]

variable [FiniteDimensional ℂ L]

include hσ₀ hτ hC in
/-- `τ(W) ∘ σ_X = σ_{X + W - σ₀ W} ∘ τ(W)`. -/
theorem torus_comp_twist (X W : H) (x : L) :
    τ W (torusTwist σ₀ τ X x) =
      torusTwist σ₀ τ (X + W - cartanTwist σ₀ hσ₀ W) (τ W x) := by
  have key := linearMap_ext_weightSpace hC
    (f := (τ W).toLieHom.toLinearMap ∘ₗ torusTwist σ₀ τ X)
    (g := torusTwist σ₀ τ (X + W - cartanTwist σ₀ hσ₀ W) ∘ₗ (τ W).toLieHom.toLinearMap)
    (fun χ hχ y hy => by
      have hσy := map_mem_weightSpace σ₀ hσ₀ hy
      have hχ' : weightSpace L (twistWeight σ₀ hσ₀ χ) ≠ ⊥ := iterate_twistWeight_ne_bot σ₀ hσ₀ hχ 1
      have htw : twistWeight σ₀ hσ₀ χ (cartanTwist σ₀ hσ₀ W) = χ W := by simp [twistWeight]
      have hlin : twistWeight σ₀ hσ₀ χ (X + W - cartanTwist σ₀ hσ₀ W) =
          twistWeight σ₀ hσ₀ χ X + twistWeight σ₀ hσ₀ χ W - χ W := by
        have h1 := (weightForm hχ').map_sub (X + W) (cartanTwist σ₀ hσ₀ W)
        have h2 := (weightForm hχ').map_add X W
        simp only [weightForm_apply] at h1 h2
        rw [h1, h2, htw]
      change τ W (τ X (σ₀ y)) = τ (X + W - cartanTwist σ₀ hσ₀ W) (σ₀ (τ W y))
      rw [hτ W χ y hy, map_smul, hτ X _ _ hσy, map_smul, hτ W _ _ hσy, map_smul,
        hτ (X + W - cartanTwist σ₀ hσ₀ W) _ _ hσy, smul_smul, smul_smul, ← Complex.exp_add,
        ← Complex.exp_add, hlin]
      congr 2
      ring)
  exact LinearMap.congr_fun key x

include hσ₀ hτ hC in
/-- Conjugation by `τ(W)` preserves regularity: `σ_{X + W - σ₀ W}` is regular with `σ_X`. -/
theorem isRegularTwist_conj {X : H} (hX : IsRegularTwist H (σ₀.trans (τ X))) (W : H) :
    IsRegularTwist H (σ₀.trans (τ (X + W - cartanTwist σ₀ hσ₀ W))) := by
  refine ⟨twist_mem σ₀ hσ₀ τ hτ hC _, fun x hx => ?_⟩
  set y := τ (-W) x with hy
  have hxy : τ W y = x := torus_neg_apply τ hτ hC W x
  have h1 : τ W (torusTwist σ₀ τ X y) = τ W y := by
    rw [torus_comp_twist σ₀ hσ₀ τ hτ hC, hxy]
    exact hx
  have h2 : (σ₀.trans (τ X)) y = y := (τ W).injective h1
  have hyH : y ∈ H := hX.2 y h2
  rw [← hxy, torus_apply_cartan τ hτ hC W hyH]
  exact hyH

include hτ in
omit [FiniteDimensional ℂ L] in
/-- `τ(W)` preserves `𝔮`. -/
theorem torus_mem_rootSubmodule (W : H) {x : L} (hx : x ∈ rootSubmodule H) :
    τ W x ∈ rootSubmodule H := by
  have hle : rootSubmodule H ≤ (rootSubmodule H).comap (τ W).toLieHom.toLinearMap := by
    refine iSup₂_le fun χ hχ y hy => ?_
    rw [Submodule.mem_comap]
    change τ W y ∈ rootSubmodule H
    rw [hτ W χ y hy]
    exact Submodule.smul_mem _ _ (ArthurCasimir.weightSpace_le_rootSubmodule hχ hy)
  exact hle hx

omit [FiniteDimensional ℂ L] in
/-- The restriction of `τ(W)` to `𝔮`. -/
def torusRoot (W : H) : Module.End ℂ (rootSubmodule H) :=
  (τ W).toLieHom.toLinearMap.restrict fun _ hx => torus_mem_rootSubmodule τ hτ W hx

omit [FiniteDimensional ℂ L] in
theorem torusRoot_apply (W : H) (y : rootSubmodule H) : (torusRoot τ hτ W y : L) = τ W y := rfl

include hτ in
omit [FiniteDimensional ℂ L] in
/-- `τ(W)` preserves every sum of weight spaces. -/
theorem torus_le_comap_biSup (W : H) (p : (H → ℂ) → Prop) :
    (⨆ (χ : H → ℂ) (_ : p χ), (weightSpace L χ : Submodule ℂ L)) ≤
      (⨆ (χ : H → ℂ) (_ : p χ), (weightSpace L χ : Submodule ℂ L)).comap
        (τ W).toLieHom.toLinearMap := by
  refine iSup₂_le fun χ hχ y hy => ?_
  rw [Submodule.mem_comap]
  change τ W y ∈ _
  rw [hτ W χ y hy]
  exact Submodule.smul_mem _ _
    (le_iSup₂ (f := fun χ (_ : p χ) => (weightSpace L χ : Submodule ℂ L)) χ hχ hy)

end Torus

section Enveloping

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- `τ̃` intertwines `R_{σ x} - L_x` and `R_{σ' (g x)} - L_{g x}` when `g σ = σ' g`. -/
theorem envelopingMap_twistedCommutator_conj (σ σ' : L →ₗ[ℂ] L) (g : L →ₗ⁅ℂ⁆ L)
    (hg : ∀ x, g (σ x) = σ' (g x)) (x : L) (u : U) :
    envelopingMap g (twistedCommutator σ x u) =
      twistedCommutator σ' (g x) (envelopingMap g u) := by
  simp only [twistedCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap, map_sub, map_mul,
    envelopingMap_ι, hg]

variable (H : LieSubalgebra ℂ L)

theorem lift_envelopingMap_conj (σ σ' : L →ₗ[ℂ] L) (g : L →ₗ⁅ℂ⁆ L)
    (hg : ∀ x, g (σ x) = σ' (g x))
    (ρ : Module.End ℂ (rootSubmodule H)) (hρ : ∀ y, (ρ y : L) = g y)
    (t : TensorAlgebra ℂ (rootSubmodule H)) (u : U) :
    TensorAlgebra.lift ℂ ((twistedCommutator σ' ∘ₗ (rootSubmodule H).subtype) ∘ₗ ρ) t
        (envelopingMap g u) =
      envelopingMap g (TensorAlgebra.lift ℂ (twistedCommutator σ ∘ₗ (rootSubmodule H).subtype)
        t u) := by
  induction t using TensorAlgebra.induction generalizing u with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι y =>
    simp only [TensorAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, hρ, envelopingMap_twistedCommutator_conj σ σ' g hg]
  | mul s t hs ht =>
    simp only [map_mul, Module.End.mul_apply, ht, hs]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht]

/-- `Γ_{σ'} ∘ (Tens(ρ) ⊗ 1) = τ̃ ∘ Γ_σ` when `g σ = σ' g`, `g` fixes `𝔥` and `ρ = g|_𝔮`. -/
theorem symmetricHarishChandraMap_conj (σ σ' : L →ₗ[ℂ] L) (g : L →ₗ⁅ℂ⁆ L)
    (hg : ∀ x, g (σ x) = σ' (g x)) (hgH : ∀ h : L, h ∈ H → g h = h)
    (ρ : Module.End ℂ (rootSubmodule H)) (hρ : ∀ y, (ρ y : L) = g y)
    (s : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H) :
    symmetricHarishChandraMap H σ'
        (TensorProduct.map (symTensMap (rootSubmodule H) ρ) LinearMap.id s) =
      envelopingMap g (symmetricHarishChandraMap H σ s) := by
  rw [symmetricHarishChandraMap_eq_hcSymMapOf, symmetricHarishChandraMap_eq_hcSymMapOf,
    hcSymMapOf_symTensMap]
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    simp only [hcSymMapOf, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      Submodule.subtype_apply, LinearMap.id_coe, id_eq, hcMapOf_tmul]
    conv_lhs => rw [← envelopingMap_cartanEnveloping H g hgH m]
    rw [lift_envelopingMap_conj H σ σ' g hg ρ hρ]
  | add s s' hs hs' => simp only [map_add, hs, hs']

/-- `τ̃` on the image of the tensor algebra of `𝔮`. -/
theorem rootTensorEnveloping_tensMap (g : L →ₗ⁅ℂ⁆ L) (ρ : Module.End ℂ (rootSubmodule H))
    (hρ : ∀ y, (ρ y : L) = g y) (t : TensorAlgebra ℂ (rootSubmodule H)) :
    rootTensorEnveloping H (tensMap (rootSubmodule H) ρ t) =
      envelopingMap g (rootTensorEnveloping H t) := by
  have key : (rootTensorEnveloping H).comp (tensMap (rootSubmodule H) ρ) =
      (envelopingMap g).comp (rootTensorEnveloping H) := by
    apply TensorAlgebra.hom_ext
    ext y
    simp [rootTensorEnveloping, TensorAlgebra.lift_ι_apply, hρ]
    exact (envelopingMap_ι g (y : L)).symm
  exact AlgHom.congr_fun key t

end Enveloping

section ArthurConstant

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L

theorem envelopingMap_abelianEnveloping (A : LieSubalgebra ℂ L) (g : L →ₗ⁅ℂ⁆ L)
    (hgA : ∀ x : L, x ∈ A → g x = x) (s : SymmetricAlgebra ℂ A) :
    envelopingMap g (abelianEnveloping A s) = abelianEnveloping A s := by
  rw [abelianEnveloping, LinearMap.comp_apply,
    Langlands.Algebra.UniversalEnveloping.map_symmetricAlgebraSymmetrize ℂ L
      (envelopingMap g) g.toLinearMap (fun x => envelopingMap_ι g x)]
  congr 1
  have hcomp : (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp g.toLinearMap)).comp
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype)) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype) := by
    apply SymmetricAlgebra.algHom_ext
    ext h
    simp [SymmetricAlgebra.lift_ι_apply, hgA h h.2]
  exact AlgHom.congr_fun hcomp s

theorem envelopingMap_mem_generatorRightIdeal (P : Submodule ℂ L) (g : L →ₗ⁅ℂ⁆ L)
    (hgP : ∀ x ∈ P, g x ∈ P) {u : U} (hu : u ∈ generatorRightIdeal P) :
    envelopingMap g u ∈ generatorRightIdeal P := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, b, rfl⟩ := hu
    rw [map_mul, envelopingMap_ι]
    exact Submodule.subset_span ⟨g x, hgP x hx, envelopingMap g b, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

theorem envelopingMap_mem_generatedEnveloping (V : LieSubalgebra ℂ L) (g : L →ₗ⁅ℂ⁆ L)
    (hgV : ∀ x ∈ V, g x ∈ V) {u : U} (hu : u ∈ generatedEnveloping V) :
    envelopingMap g u ∈ generatedEnveloping V := by
  have hle : generatedEnveloping V ≤ (generatedEnveloping V).comap (envelopingMap g) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    change envelopingMap g (UniversalEnvelopingAlgebra.ι ℂ x) ∈ generatedEnveloping V
    rw [envelopingMap_ι]
    exact Algebra.subset_adjoin ⟨g x, hgV x hx, rfl⟩
  exact hle hu

theorem envelopingMap_mem_oppositeComponent (A V : LieSubalgebra ℂ L) (g : L →ₗ⁅ℂ⁆ L)
    (hgA : ∀ x : L, x ∈ A → g x = x) (hgV : ∀ x ∈ V, g x ∈ V) {u : U}
    (hu : u ∈ oppositeComponent A V) : envelopingMap g u ∈ oppositeComponent A V := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s, y, hy, x, hx, rfl⟩ := hu
    rw [map_mul, map_mul, envelopingMap_abelianEnveloping A g hgA, envelopingMap_ι]
    exact Submodule.subset_span ⟨s, envelopingMap g y,
      envelopingMap_mem_generatedEnveloping V g hgV hy, g x, hgV x hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- An automorphism preserving `𝔭₁` and `𝔲` and fixing `𝔞` maps Arthur decompositions to
Arthur decompositions with the same `Sym(𝔞)`-component. -/
theorem isArthurDecomposition_envelopingMap {P₁ A V : LieSubalgebra ℂ L} (g : L →ₗ⁅ℂ⁆ L)
    (hgP : ∀ x ∈ P₁, g x ∈ P₁) (hgA : ∀ x : L, x ∈ A → g x = x) (hgV : ∀ x ∈ V, g x ∈ V)
    {Y : U} {s : SymmetricAlgebra ℂ A} (h : IsArthurDecomposition P₁ A V Y s) :
    IsArthurDecomposition P₁ A V (envelopingMap g Y) s := by
  obtain ⟨Y', hY', Y'', hY'', rfl⟩ := h
  refine ⟨envelopingMap g Y', envelopingMap_mem_generatorRightIdeal _ g hgP hY',
    envelopingMap g Y'', envelopingMap_mem_oppositeComponent A V g hgA hgV hY'', ?_⟩
  rw [map_add, map_add, envelopingMap_abelianEnveloping A g hgA]

variable {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `c^G_M(τ̃ Y) = c^G_M(Y)` for an automorphism preserving every `𝔭₁` and `𝔲` and fixing `𝔞`. -/
theorem arthurConstant_envelopingMap [FiniteDimensional ℂ L]
    (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H) (D : RealLeviDatum L H E)
    (ν : D.A →ₗ[ℂ] ℂ) (g : L →ₗ⁅ℂ⁆ L)
    (hgP : ∀ S ∈ parabolics D.R D.a, ∀ x ∈ D.P₁ S, g x ∈ D.P₁ S)
    (hgA : ∀ x : L, x ∈ D.A → g x = x)
    (hgV : ∀ S ∈ parabolics D.R D.a, ∀ x ∈ D.V S, g x ∈ D.V S) (Y : U) :
    D.arthurConstant ν (envelopingMap g Y) = D.arthurConstant ν Y := by
  unfold RealLeviDatum.arthurConstant
  refine Finset.sum_congr rfl fun S hS => ?_
  have huniq := fun Y => ArthurCasimir.unique_of_hAD D hAD hC hS Y
  rw [ArthurCasimir.arthurProjection_eq huniq (isArthurDecomposition_envelopingMap g (hgP S hS)
    hgA (hgV S hS) (ArthurCasimir.isArthurDecomposition_arthurProjection huniq Y))]

variable [FiniteDimensional ℂ L]
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X)) (hC : IsSplitCartan H)
  (D : RealLeviDatum L H E)

include hτ hC in
omit [FiniteDimensional ℂ L] in
/-- `B(τ(W) x, h) = B(x, h)` for `h ∈ 𝔥`. -/
theorem form_torus (W : H) (x : L) {h : L} (hh : h ∈ H) : D.B (τ W x) h = D.B x h := by
  have key := linearMap_ext_weightSpace hC (f := D.B.flip h ∘ₗ (τ W).toLieHom.toLinearMap)
    (g := D.B.flip h) (fun χ hχ y hy => by
      change D.B (τ W y) h = D.B y h
      rw [hτ W χ y hy]
      by_cases hχ0 : χ = 0
      · subst hχ0
        rw [Pi.zero_apply, Complex.exp_zero, one_smul]
      · have h0 : D.B y h = 0 := ArthurCasimir.form_cartan_rootSubmodule_eq_zero hC D.B
          D.B_invariant (ArthurCasimir.weightSpace_le_rootSubmodule hχ0 hy) hh
        rw [map_smul, LinearMap.smul_apply, h0, smul_zero])
  exact LinearMap.congr_fun key x

include hτ hC in
omit [FiniteDimensional ℂ L] in
theorem torus_mem_m₁ (W : H) {x : L} (hx : x ∈ D.m₁) : τ W x ∈ D.m₁ := by
  rw [ArthurCasimir.mem_m₁_iff] at hx ⊢
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · have hzH : z ∈ H := ArthurCasimir.A_le D hz
    rw [← torus_apply_cartan τ hτ hC W hzH, ← LieEquiv.map_lie, hx.1 z hz, map_zero]
  · rw [form_torus τ hτ hC D W x (D.ι y).2]
    exact hx.2 y

include hτ hC in
/-- `c^G_M(τ̃(W) Y) = c^G_M(Y)`. -/
theorem arthurConstant_torus (hAD : ArthurDecompositionStatement.{v}) (ν : D.A →ₗ[ℂ] ℂ) (W : H)
    (Y : U) : D.arthurConstant ν (envelopingMap (τ W).toLieHom Y) = D.arthurConstant ν Y := by
  refine arthurConstant_envelopingMap hAD hC D ν (τ W).toLieHom (fun S hS x hx => ?_)
    (fun x hx => torus_apply_cartan τ hτ hC W (ArthurCasimir.A_le D hx)) (fun S hS x hx => ?_) Y
  · have hx' : x ∈ (D.P₁ S).toSubmodule := hx
    rw [D.P₁_eq S hS] at hx'
    change τ W x ∈ (D.P₁ S).toSubmodule
    rw [D.P₁_eq S hS]
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx'
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (torus_mem_m₁ τ hτ hC D W hy))
      (Submodule.mem_sup_right (torus_le_comap_biSup τ hτ W _ hw))
  · have hx' : x ∈ (D.V S).toSubmodule := hx
    rw [D.V_eq S hS] at hx'
    change τ W x ∈ (D.V S).toSubmodule
    rw [D.V_eq S hS]
    exact torus_le_comap_biSup τ hτ W _ hx'

end ArthurConstant

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
