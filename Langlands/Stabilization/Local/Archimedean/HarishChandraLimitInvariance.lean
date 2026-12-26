import Langlands.Stabilization.Local.Archimedean.HarishChandraExpansionFamily
import Langlands.Stabilization.Local.Archimedean.HarishChandraCoefficients

/-! # Invariance of Harish-Chandra preimages under the torus

An automorphism `τ` of `𝔤` acting on each weight space `𝔤_χ` of a split Cartan subalgebra `𝔥`
by `exp χ(X)` extends to an algebra automorphism `τ̃` of `U(𝔤)`, and `τ̃` fixes every element
commuting with `X`. If `τ` commutes with `σ` and fixes `𝔥`, then `Γ_σ` intertwines `Tens(τ|𝔮) ⊗ 1`
with `τ̃`. Hence a preimage of such an element under an injective `Γ_σ` is fixed by
`Tens(τ|𝔮) ⊗ 1`. -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

section Eigen

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- If `M` is the sum of submodules `E c` on which `D` acts by the scalar `c`, every vector killed
by `D` lies in `E 0`. -/
theorem mem_of_mem_iSup_eigenspace (D : Module.End ℂ M) (E : ℂ → Submodule ℂ M)
    (hE : ∀ c, E c ≤ D.eigenspace c) {m : M} (hm : m ∈ ⨆ c, E c) (hD : D m = 0) :
    m ∈ E 0 := by
  rw [iSup_split_single E 0, Submodule.mem_sup] at hm
  obtain ⟨m₀, hm₀, m', hm', rfl⟩ := hm
  have hD₀ : D m₀ = 0 := by
    have h := hE 0 hm₀
    rwa [Module.End.mem_eigenspace_iff, zero_smul] at h
  have h0 : m' ∈ D.eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    rwa [map_add, hD₀, zero_add] at hD
  have h1 : m' ∈ ⨆ (c : ℂ) (_ : c ≠ 0), D.eigenspace c :=
    (iSup₂_mono fun c _ => hE c) hm'
  have hm'0 : m' = 0 :=
    Submodule.disjoint_def.mp ((Module.End.eigenspaces_iSupIndep D) 0) m' h0 h1
  rw [hm'0, add_zero]
  exact hm₀

end Eigen

section Enveloping

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- The algebra endomorphism `τ̃` of `U(𝔤)` extending a Lie algebra endomorphism `τ` of `𝔤`. -/
def envelopingMap (τ : L →ₗ⁅ℂ⁆ L) : U →ₐ[ℂ] U :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp τ)

@[simp] theorem envelopingMap_ι (τ : L →ₗ⁅ℂ⁆ L) (x : L) :
    envelopingMap τ (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ (τ x) := by
  rw [envelopingMap, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]

/-- The inner derivation `u ↦ a u - u a` of `U(𝔤)`. -/
def innerDerivation (a : U) : Module.End ℂ U :=
  LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a

theorem innerDerivation_apply (a u : U) : innerDerivation a u = a * u - u * a := rfl

/-- The vectors of `U(𝔤)` on which the inner derivation of `a` acts by `c` and `ρ` acts by
`exp c`. -/
def expWeightPart (a : U) (ρ : U →ₐ[ℂ] U) (c : ℂ) : Submodule ℂ U :=
  Module.End.eigenspace (innerDerivation a) c ⊓
    Module.End.eigenspace (ρ.toLinearMap : Module.End ℂ U) (Complex.exp c)

theorem mem_expWeightPart {a : U} {ρ : U →ₐ[ℂ] U} {c : ℂ} {u : U} :
    u ∈ expWeightPart a ρ c ↔ a * u - u * a = c • u ∧ ρ u = Complex.exp c • u := by
  rw [expWeightPart, Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    Module.End.mem_eigenspace_iff]
  rfl

theorem mul_mem_expWeightPart {a : U} {ρ : U →ₐ[ℂ] U} {c d : ℂ} {u v : U}
    (hu : u ∈ expWeightPart a ρ c) (hv : v ∈ expWeightPart a ρ d) :
    u * v ∈ expWeightPart a ρ (c + d) := by
  rw [mem_expWeightPart] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · have h : a * (u * v) - u * v * a = (a * u - u * a) * v + u * (a * v - v * a) := by
      noncomm_ring
    rw [h, hu.1, hv.1, smul_mul_assoc, mul_smul_comm, add_smul]
  · rw [map_mul, hu.2, hv.2, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.exp_add]

/-- The sum of the parts `expWeightPart a ρ c` is closed under multiplication. -/
theorem mul_mem_iSup_expWeightPart {a : U} {ρ : U →ₐ[ℂ] U} {u v : U}
    (hu : u ∈ ⨆ c, expWeightPart a ρ c) (hv : v ∈ ⨆ c, expWeightPart a ρ c) :
    u * v ∈ ⨆ c, expWeightPart a ρ c := by
  induction hu using Submodule.iSup_induction' with
  | mem c u hu =>
    induction hv using Submodule.iSup_induction' with
    | mem d v hv =>
      exact Submodule.mem_iSup_of_mem (c + d) (mul_mem_expWeightPart hu hv)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact Submodule.add_mem _ hu hw

/-- If the image of every generator lies in the sum of the parts `expWeightPart a ρ c`, this sum
is all of `U(𝔤)`. -/
theorem mem_iSup_expWeightPart {a : U} {ρ : U →ₐ[ℂ] U}
    (hgen : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x ∈ ⨆ c, expWeightPart a ρ c) (u : U) :
    u ∈ ⨆ c, expWeightPart a ρ c := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ L) u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [AlgHom.commutes]
    change algebraMap ℂ U r ∈ _
    rw [mem_expWeightPart, Complex.exp_zero, one_smul, zero_smul,
      AlgHom.commutes, Algebra.commutes, sub_self]
    exact ⟨rfl, rfl⟩
  | ι x => exact hgen x
  | mul s t hs ht => rw [map_mul]; exact mul_mem_iSup_expWeightPart hs ht
  | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht

/-- The whole of `𝔤` is the sum of the weight spaces of a split Cartan subalgebra. -/
theorem iSup_weightSpace_toSubmodule_eq_top {H : LieSubalgebra ℂ L}
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) :
    ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, hH.iSup_weightSpace_eq_top, LieSubmodule.top_toSubmodule]

/-- An automorphism `τ` acting on each weight space `𝔤_χ` by `exp χ(X)` extends to an
automorphism of `U(𝔤)` fixing every element that commutes with `X`. -/
theorem envelopingMap_eq_self_of_commute {H : LieSubalgebra ℂ L}
    (hH : Langlands.Algebra.HarishChandra.IsSplitCartan H) (X : H) (τ : L ≃ₗ⁅ℂ⁆ L)
    (hτ : IsWeightExponential H X τ) {V : U}
    (hV : Commute (UniversalEnvelopingAlgebra.ι ℂ (X : L)) V) :
    envelopingMap τ.toLieHom V = V := by
  set a := UniversalEnvelopingAlgebra.ι ℂ (X : L)
  have hgen : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x ∈
      ⨆ c, expWeightPart a (envelopingMap τ.toLieHom) c := by
    intro x
    have hx : x ∈ ⨆ χ : H → ℂ, (weightSpace L χ : Submodule ℂ L) := by
      rw [iSup_weightSpace_toSubmodule_eq_top hH]; exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem χ x hx =>
      refine Submodule.mem_iSup_of_mem (χ X) ?_
      rw [mem_expWeightPart]
      have hbr : ⁅(X : L), x⁆ = χ X • x := by
        have := (mem_weightSpace χ x).mp hx X
        rwa [LieSubalgebra.coe_bracket_of_module] at this
      refine ⟨?_, ?_⟩
      · rw [← Ring.lie_def, ← LieHom.map_lie, hbr, map_smul]
      · rw [envelopingMap_ι, LieEquiv.coe_toLieHom, hτ χ x hx, map_smul]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hmem := mem_of_mem_iSup_eigenspace (innerDerivation a)
    (expWeightPart a (envelopingMap τ.toLieHom)) (fun c => inf_le_left)
    (mem_iSup_expWeightPart hgen V) (by rw [innerDerivation_apply, hV.eq, sub_self])
  rw [mem_expWeightPart, Complex.exp_zero, one_smul] at hmem
  exact hmem.2

/-- `τ̃` fixes the image of `Sym(𝔥)` when `τ` fixes `𝔥` pointwise. -/
theorem envelopingMap_cartanEnveloping (H : LieSubalgebra ℂ L) (τ : L →ₗ⁅ℂ⁆ L)
    (hτH : ∀ h : L, h ∈ H → τ h = h) (m : SymmetricAlgebra ℂ H) :
    envelopingMap τ (cartanEnveloping H m) = cartanEnveloping H m := by
  rw [cartanEnveloping, LinearMap.comp_apply,
    Langlands.Algebra.UniversalEnveloping.map_symmetricAlgebraSymmetrize ℂ L
      (envelopingMap τ) τ.toLinearMap (fun x => envelopingMap_ι τ x)]
  congr 1
  have hcomp : (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L).comp τ.toLinearMap)).comp
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ H.toSubmodule.subtype)) =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ H.toSubmodule.subtype) := by
    apply SymmetricAlgebra.algHom_ext
    ext h
    simp [SymmetricAlgebra.lift_ι_apply, hτH h h.2]
  exact AlgHom.congr_fun hcomp m

/-- `τ̃` intertwines the twisted commutators of `x` and of `τ x` when `τ` commutes with `σ`. -/
theorem envelopingMap_twistedCommutator (σ : L →ₗ[ℂ] L) (τ : L →ₗ⁅ℂ⁆ L)
    (hστ : ∀ x, τ (σ x) = σ (τ x)) (x : L) (u : U) :
    envelopingMap τ (twistedCommutator σ x u) = twistedCommutator σ (τ x) (envelopingMap τ u) := by
  simp only [twistedCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.flip_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap, map_sub, map_mul,
    envelopingMap_ι, hστ]

variable (H : LieSubalgebra ℂ L)

/-- The tensor algebra form of `envelopingMap_twistedCommutator`. -/
theorem lift_envelopingMap (σ : L →ₗ[ℂ] L) (τ : L →ₗ⁅ℂ⁆ L) (hστ : ∀ x, τ (σ x) = σ (τ x))
    (ρ : Module.End ℂ (rootSubmodule H)) (hρ : ∀ y, (ρ y : L) = τ y)
    (t : TensorAlgebra ℂ (rootSubmodule H)) (u : U) :
    TensorAlgebra.lift ℂ ((twistedCommutator σ ∘ₗ (rootSubmodule H).subtype) ∘ₗ ρ) t
        (envelopingMap τ u) =
      envelopingMap τ (TensorAlgebra.lift ℂ (twistedCommutator σ ∘ₗ (rootSubmodule H).subtype)
        t u) := by
  induction t using TensorAlgebra.induction generalizing u with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | ι y =>
    simp only [TensorAlgebra.lift_ι_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.subtype_apply, hρ, envelopingMap_twistedCommutator σ τ hστ]
  | mul s t hs ht =>
    simp only [map_mul, Module.End.mul_apply, ht, hs]
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht]

/-- `Γ_σ ∘ (Tens(ρ) ⊗ 1) = τ̃ ∘ Γ_σ` when `ρ` is the restriction to `𝔮` of an endomorphism `τ`
commuting with `σ` and fixing `𝔥`. -/
theorem symmetricHarishChandraMap_map_symTensMap (σ : L →ₗ[ℂ] L) (τ : L →ₗ⁅ℂ⁆ L)
    (hστ : ∀ x, τ (σ x) = σ (τ x)) (hτH : ∀ h : L, h ∈ H → τ h = h)
    (ρ : Module.End ℂ (rootSubmodule H)) (hρ : ∀ y, (ρ y : L) = τ y)
    (s : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H) :
    symmetricHarishChandraMap H σ
        (TensorProduct.map (symTensMap (rootSubmodule H) ρ) LinearMap.id s) =
      envelopingMap τ (symmetricHarishChandraMap H σ s) := by
  rw [symmetricHarishChandraMap_eq_hcSymMapOf, hcSymMapOf_symTensMap]
  induction s using TensorProduct.inductionOn with
  | tmul t m =>
    simp only [hcSymMapOf, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      Submodule.subtype_apply, LinearMap.id_coe, id_eq, hcMapOf_tmul]
    conv_lhs => rw [← envelopingMap_cartanEnveloping H τ hτH m]
    rw [lift_envelopingMap H σ τ hστ ρ hρ]
  | add s s' hs hs' => simp only [map_add, hs, hs']

/-- A transported preimage of an element fixed by `τ̃` under an injective `Γ_σ` is fixed by
`Tens(τ|𝔮) ⊗ 1`. -/
theorem map_symTensMap_transportFamily (σ : L →ₗ[ℂ] L)
    (hinj : Function.Injective (symmetricHarishChandraMap H σ)) (τ : L →ₗ⁅ℂ⁆ L)
    (hστ : ∀ x, τ (σ x) = σ (τ x)) (hτH : ∀ h : L, h ∈ H → τ h = h)
    (ρ : Module.End ℂ (rootSubmodule H)) (hρ : ∀ y, (ρ y : L) = τ y) {V : U}
    (hV : envelopingMap τ V = V)
    (u : Module.End ℂ (rootSubmodule H) →
      symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H)
    (hu : ∀ C, hcFamilyMap H (rootSubmodule H) C (u C) = V)
    (C : Module.End ℂ (rootSubmodule H)) (hC : ∀ y : rootSubmodule H, σ (C y : L) - (C y : L) = y) :
    TensorProduct.map (symTensMap (rootSubmodule H) ρ) LinearMap.id
        (transportFamily H (rootSubmodule H) u C) =
      transportFamily H (rootSubmodule H) u C := by
  apply hinj
  rw [symmetricHarishChandraMap_map_symTensMap H σ τ hστ hτH ρ hρ,
    symmetricHarishChandraMap_transportFamily H σ u C hC, hu, hV]

end Enveloping

end Langlands.Stabilization.Local.Archimedean
