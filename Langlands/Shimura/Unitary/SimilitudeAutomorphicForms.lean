import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions

/-!
# Automorphic forms on the Harris similitude group

For the Harris similitude group `GG` of `D.rationalInvolution`, an automorphic form
(`CentralSimpleUnitaryData.automorphicForms`) is a smooth function `φ` on
`GG(ℝ) × GG(𝔸_f)` (smooth in the archimedean variable) such that

* (a) `φ(γ p) = φ(p)` for every `γ ∈ GG(ℚ)`;
* (b) `φ` is right invariant under some compact open subgroup of `GG(𝔸_f)`;
* (c) `φ` is `K_∞`-finite on the right;
* (d) `φ` is `Z(𝔤_ℂ)`-finite.

The space of automorphic forms is stable under the right derivatives `R(x)` (`x ∈ 𝔤_ℂ`), under
right translation by `K_∞` and under right translation by `GG(𝔸_f)`, so it carries a Lie algebra
action of `𝔤_ℂ` (`automorphicLie`), a representation of `K_∞` (`automorphicKAction`) and a
representation of `GG(𝔸_f)` (`automorphicFiniteAction`), with
`k R(x) k⁻¹ = R(Ad(k) x)` and the `GG(𝔸_f)`-action commuting with the other two.
See `SimilitudeAutomorphicForms.md`.
-/

noncomputable section

open scoped TensorProduct
open NumberField Algebra

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open AlgebraInvolution Langlands.FiniteVectors

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-! ### Commutation of the two translations -/

/-- Right translations by `GG(ℝ)` and by `GG(𝔸_f)` commute. -/
theorem finiteTranslation_mul_realTranslation (h : D.rationalInvolution.FiniteAdelicPoints)
    (k : D.rationalInvolution.Points ℝ) :
    D.finiteTranslation h * D.realTranslation k = D.realTranslation k * D.finiteTranslation h := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext p
  simp only [Module.End.mul_apply, finiteTranslation_apply_coe, realTranslation_apply_coe]

/-! ### The four conditions -/

/-- **Condition (a)**: the smooth functions that are left invariant under `GG(ℚ)`,
`φ(γ p) = φ(p)` for `γ ∈ GG(ℚ)` embedded diagonally in `GG(ℝ) × GG(𝔸_f)`. -/
def rationalInvariants : Submodule ℂ D.smoothFunctions where
  carrier := {φ | ∀ (γ : D.rationalInvolution.similitudes) (p : D.AdelicPoints),
    (φ : D.AdelicPoints → ℂ) (D.rationalDiagonal γ * p) = (φ : D.AdelicPoints → ℂ) p}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro φ ψ hφ hψ γ p
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [hφ γ p, hψ γ p]
  smul_mem' := by
    intro a φ hφ γ p
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [hφ γ p]

/-- **Condition (b)**: the smooth functions that are right invariant under some compact open
subgroup `L` of `GG(𝔸_f)`, `φ(x, y u) = φ(x, y)` for `u ∈ L`. -/
def levelInvariants : Submodule ℂ D.smoothFunctions where
  carrier := {φ | ∃ L : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
    ∀ u ∈ L.subgroup, D.finiteTranslation u φ = φ}
  zero_mem' := by
    have := D.finite_rat
    obtain ⟨H, hH, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      D.rationalInvolution.FiniteAdelicPoints).mp
        D.rationalInvolution.isLocallyProfinite_finiteAdelicPoints).2 Set.univ Filter.univ_mem
    exact ⟨⟨H, hH⟩, fun u _ => map_zero _⟩
  add_mem' := by
    rintro φ ψ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    have := D.finite_rat
    refine ⟨⟨L₁.openSubgroup ⊓ L₂.openSubgroup,
      L₁.isCompact.inter_right L₂.openSubgroup.isClosed⟩, fun u hu => ?_⟩
    rw [map_add, h₁ u hu.1, h₂ u hu.2]
  smul_mem' := by
    rintro a φ ⟨L, h⟩
    exact ⟨L, fun u hu => by rw [map_smul, h u hu]⟩

/-- Right translation by `K_∞ ⊆ GG(ℝ)`. -/
abbrev archimedeanTranslation :
    Representation ℂ (D.archimedeanCentralizer C) D.smoothFunctions :=
  D.realTranslation.comp (D.archimedeanCentralizer C).subtype

/-- **Condition (c)**: the smooth functions that are `K_∞`-finite on the right, i.e. whose
right `K_∞`-translates span a finite-dimensional space. -/
def archimedeanFiniteVectors : Submodule ℂ D.smoothFunctions :=
  (subrepresentation (D.archimedeanTranslation C)).toSubmodule

/-- **Condition (d)**: the `Z(𝔤_ℂ)`-finite smooth functions. -/
def centerFiniteVectors : Submodule ℂ D.smoothFunctions :=
  (subrepresentation (D.centerAction C).toMonoidHom).toSubmodule

/-- The smooth functions on `GG(ℝ) × GG(𝔸_f)` satisfying the conditions (a) left
`GG(ℚ)`-invariance, (b) right invariance under a compact open subgroup of `GG(𝔸_f)`,
(c) right `K_∞`-finiteness and (d) `Z(𝔤_ℂ)`-finiteness: the automorphic forms, as a subspace of
the smooth functions. -/
def smoothAutomorphicForms : Submodule ℂ D.smoothFunctions :=
  D.rationalInvariants ⊓ D.levelInvariants ⊓ D.archimedeanFiniteVectors C ⊓
    D.centerFiniteVectors C

/-- The four conditions defining automorphic forms, written out. -/
theorem mem_smoothAutomorphicForms_iff (φ : D.smoothFunctions) :
    φ ∈ D.smoothAutomorphicForms C ↔
      (∀ (γ : D.rationalInvolution.similitudes) (p : D.AdelicPoints),
        (φ : D.AdelicPoints → ℂ) (D.rationalDiagonal γ * p) = (φ : D.AdelicPoints → ℂ) p) ∧
      (∃ L : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
        ∀ u ∈ L.subgroup, ∀ p : D.AdelicPoints,
          (φ : D.AdelicPoints → ℂ) (p.1, p.2 * u) = (φ : D.AdelicPoints → ℂ) p) ∧
      IsFiniteVector (D.archimedeanTranslation C) φ ∧
      D.IsCenterFinite C φ := by
  have hb : ∀ u : D.rationalInvolution.FiniteAdelicPoints,
      D.finiteTranslation u φ = φ ↔ ∀ p : D.AdelicPoints,
        (φ : D.AdelicPoints → ℂ) (p.1, p.2 * u) = (φ : D.AdelicPoints → ℂ) p := by
    intro u
    rw [Subtype.ext_iff, funext_iff]
    simp only [finiteTranslation_apply_coe]
  simp only [smoothAutomorphicForms, Submodule.mem_inf, and_assoc]
  apply and_congr Iff.rfl
  apply and_congr _ Iff.rfl
  change (∃ L : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
    ∀ u ∈ L.subgroup, D.finiteTranslation u φ = φ) ↔ _
  simp only [hb]

/-- **Automorphic forms on `GG`**: the complex functions on `GG(ℝ) × GG(𝔸_f)` that are smooth in
the archimedean variable and satisfy the conditions (a) left `GG(ℚ)`-invariance, (b) right
invariance under a compact open subgroup of `GG(𝔸_f)`, (c) right `K_∞`-finiteness and
(d) `Z(𝔤_ℂ)`-finiteness (`mem_automorphicForms_iff`). No growth condition is imposed. -/
def automorphicForms : Submodule ℂ (D.AdelicPoints → ℂ) :=
  (D.smoothAutomorphicForms C).map D.smoothFunctions.subtype

theorem mem_automorphicForms_iff_smooth (f : D.AdelicPoints → ℂ) :
    f ∈ D.automorphicForms C ↔
      ∃ hf : f ∈ D.smoothFunctions, (⟨f, hf⟩ : D.smoothFunctions) ∈ D.smoothAutomorphicForms C := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ.2, hψ⟩
  · rintro ⟨hf, h⟩
    exact ⟨⟨f, hf⟩, h, rfl⟩

/-- **The definition of automorphic forms, written out**: `f` is smooth in the archimedean
variable, `f(γ p) = f(p)` for `γ ∈ GG(ℚ)`, `f(x, y u) = f(x, y)` for `u` in a compact open
subgroup of `GG(𝔸_f)`, `f` is right `K_∞`-finite and `f` is `Z(𝔤_ℂ)`-finite. -/
theorem mem_automorphicForms_iff (f : D.AdelicPoints → ℂ) :
    f ∈ D.automorphicForms C ↔
      ∃ hf : f ∈ D.smoothFunctions,
        (∀ (γ : D.rationalInvolution.similitudes) (p : D.AdelicPoints),
          f (D.rationalDiagonal γ * p) = f p) ∧
        (∃ L : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
          ∀ u ∈ L.subgroup, ∀ p : D.AdelicPoints, f (p.1, p.2 * u) = f p) ∧
        IsFiniteVector (D.archimedeanTranslation C) (⟨f, hf⟩ : D.smoothFunctions) ∧
        D.IsCenterFinite C ⟨f, hf⟩ := by
  rw [mem_automorphicForms_iff_smooth]
  exact exists_congr fun hf => D.mem_smoothAutomorphicForms_iff C ⟨f, hf⟩

/-! ### Stability under the right derivatives -/

/-- `R_X` preserves left `GG(ℚ)`-invariance. -/
theorem smoothDerivative_mem_rationalInvariants (X : D.realLieAlgebra) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.rationalInvariants) : D.smoothDerivative C X φ ∈ D.rationalInvariants := by
  intro γ p
  simp only [smoothDerivative_apply_coe, rightDerivative]
  congr 1
  funext t
  rw [← hφ γ (p.1 * D.pointsExp C (t • X), p.2)]
  refine congrArg (φ : D.AdelicPoints → ℂ) (Prod.ext ?_ rfl)
  change (D.rationalDiagonal γ).1 * p.1 * D.pointsExp C (t • X) =
    (D.rationalDiagonal γ).1 * (p.1 * D.pointsExp C (t • X))
  rw [mul_assoc]

/-- `R(x)` preserves left `GG(ℚ)`-invariance. -/
theorem smoothLie_mem_rationalInvariants (x : D.complexLieAlgebra) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.rationalInvariants) : D.smoothLie C x φ ∈ D.rationalInvariants := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy
  | tmul z X =>
    rw [smoothLie_tmul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ z (D.smoothDerivative_mem_rationalInvariants C X hφ)

/-- `R(x)` preserves right invariance under compact open subgroups of `GG(𝔸_f)`. -/
theorem smoothLie_mem_levelInvariants (x : D.complexLieAlgebra) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.levelInvariants) : D.smoothLie C x φ ∈ D.levelInvariants := by
  obtain ⟨L, hL⟩ := hφ
  refine ⟨L, fun u hu => ?_⟩
  have h := LinearMap.congr_fun (D.finiteTranslation_smoothLie C u x) φ
  rw [Module.End.mul_apply, Module.End.mul_apply, hL u hu] at h
  exact h

omit [IsScalarTower E K A] in
/-- `𝔤_ℂ` is finite-dimensional. -/
theorem finite_complexLieAlgebra : Module.Finite ℂ D.complexLieAlgebra := by
  have := D.finite_rat
  have : Module.Finite ℝ D.realLieAlgebra :=
    Module.Finite.of_injective
      ({ toFun := Subtype.val
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : D.realLieAlgebra →ₗ[ℝ] ℝ ⊗[ℚ] A)
      Subtype.val_injective
  infer_instance

/-- `R(x)` preserves right `K_∞`-finiteness: the `K_∞`-translates of `R(x) φ` are the
`R(Ad(k) x) (k φ)`, which lie in the image of `𝔤_ℂ ⊗ ⟨K_∞ φ⟩`. -/
theorem smoothLie_mem_archimedeanFiniteVectors (x : D.complexLieAlgebra)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.archimedeanFiniteVectors C) :
    D.smoothLie C x φ ∈ D.archimedeanFiniteVectors C := by
  have : Module.Finite ℂ (orbitSpan (D.archimedeanTranslation C) φ) := hφ
  have := D.finite_complexLieAlgebra
  let V := orbitSpan (D.archimedeanTranslation C) φ
  let T : D.complexLieAlgebra ⊗[ℂ] V →ₗ[ℂ] D.smoothFunctions :=
    TensorProduct.lift
      (((D.smoothLie C : D.complexLieAlgebra →ₗ[ℂ] Module.End ℂ D.smoothFunctions)).compl₂
        V.subtype)
  change Module.Finite ℂ (orbitSpan (D.archimedeanTranslation C) (D.smoothLie C x φ))
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range T) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨D.complexAdjoint (k : D.rationalInvolution.Points ℝ) x ⊗ₜ
    ⟨D.archimedeanTranslation C k φ, action_mem_orbitSpan _ k φ⟩, ?_⟩
  simp only [T, TensorProduct.lift.tmul, LinearMap.compl₂_apply, Submodule.subtype_apply]
  exact (LinearMap.congr_fun (D.realTranslation_smoothLie C k x) φ).symm

/-- `R(x)` as an endomorphism of the `Z(𝔤_ℂ)`-representation. -/
def smoothLieCenterIntertwining (x : D.complexLieAlgebra) :
    Representation.IntertwiningMap (D.centerAction C).toMonoidHom
      (D.centerAction C).toMonoidHom where
  toLinearMap := D.smoothLie C x
  isIntertwining' z := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    exact D.smoothLie_centerAction C x z

/-- `R(x)` preserves `Z(𝔤_ℂ)`-finiteness. -/
theorem smoothLie_mem_centerFiniteVectors (x : D.complexLieAlgebra) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.centerFiniteVectors C) : D.smoothLie C x φ ∈ D.centerFiniteVectors C :=
  IsFiniteVector.map (D.smoothLieCenterIntertwining C x) hφ

/-- **Automorphic forms are stable under `𝔤_ℂ`**. -/
theorem smoothLie_mem_smoothAutomorphicForms (x : D.complexLieAlgebra) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.smoothAutomorphicForms C) : D.smoothLie C x φ ∈ D.smoothAutomorphicForms C := by
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hφ
  exact ⟨⟨⟨D.smoothLie_mem_rationalInvariants C x ha, D.smoothLie_mem_levelInvariants C x hb⟩,
    D.smoothLie_mem_archimedeanFiniteVectors C x hc⟩,
    D.smoothLie_mem_centerFiniteVectors C x hd⟩

/-! ### Stability under right translation by `GG(ℝ)` and `K_∞` -/

/-- Right translation by `GG(ℝ)` preserves left `GG(ℚ)`-invariance. -/
theorem realTranslation_mem_rationalInvariants (k : D.rationalInvolution.Points ℝ)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.rationalInvariants) :
    D.realTranslation k φ ∈ D.rationalInvariants := by
  intro γ p
  simp only [realTranslation_apply_coe]
  rw [← hφ γ (p.1 * k, p.2)]
  refine congrArg (φ : D.AdelicPoints → ℂ) (Prod.ext ?_ rfl)
  change (D.rationalDiagonal γ).1 * p.1 * k = (D.rationalDiagonal γ).1 * (p.1 * k)
  rw [mul_assoc]

/-- Right translation by `GG(ℝ)` preserves right invariance under compact open subgroups of
`GG(𝔸_f)`. -/
theorem realTranslation_mem_levelInvariants (k : D.rationalInvolution.Points ℝ)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.levelInvariants) :
    D.realTranslation k φ ∈ D.levelInvariants := by
  obtain ⟨L, hL⟩ := hφ
  refine ⟨L, fun u hu => ?_⟩
  have h := LinearMap.congr_fun (D.finiteTranslation_mul_realTranslation u k) φ
  rw [Module.End.mul_apply, Module.End.mul_apply, hL u hu] at h
  exact h

/-- Right translation by `K_∞` preserves right `K_∞`-finiteness. -/
theorem realTranslation_mem_archimedeanFiniteVectors {k : D.rationalInvolution.Points ℝ}
    (hk : k ∈ D.archimedeanCentralizer C) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.archimedeanFiniteVectors C) :
    D.realTranslation k φ ∈ D.archimedeanFiniteVectors C :=
  IsFiniteVector.action hφ ⟨k, hk⟩

/-- Right translation by `k ∈ GG(ℝ)` preserves `Z(𝔤_ℂ)`-finiteness: `z (k φ) = k (Ad(k⁻¹) z) φ`
with `Ad(k⁻¹) z` central. -/
theorem realTranslation_mem_centerFiniteVectors (k : D.rationalInvolution.Points ℝ)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.centerFiniteVectors C) :
    D.realTranslation k φ ∈ D.centerFiniteVectors C := by
  have : Module.Finite ℂ (orbitSpan (D.centerAction C).toMonoidHom φ) := hφ
  change Module.Finite ℂ (orbitSpan (D.centerAction C).toMonoidHom (D.realTranslation k φ))
  refine Submodule.finiteDimensional_of_le
    (S₂ := (orbitSpan (D.centerAction C).toMonoidHom φ).map (D.realTranslation k)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  refine ⟨D.centerAction C ⟨D.envelopingAdjoint k⁻¹ z,
    D.envelopingAdjoint_mem_center k⁻¹ z.2⟩ φ, action_mem_orbitSpan _ _ φ, ?_⟩
  have h := LinearMap.congr_fun
    (D.realTranslation_envelopingAction C k (D.envelopingAdjoint k⁻¹ z)) φ
  rw [Module.End.mul_apply, Module.End.mul_apply,
    D.envelopingAdjoint_envelopingAdjoint_inv] at h
  exact h

/-- **Automorphic forms are stable under right translation by `K_∞`.** -/
theorem realTranslation_mem_smoothAutomorphicForms {k : D.rationalInvolution.Points ℝ}
    (hk : k ∈ D.archimedeanCentralizer C) {φ : D.smoothFunctions}
    (hφ : φ ∈ D.smoothAutomorphicForms C) : D.realTranslation k φ ∈ D.smoothAutomorphicForms C := by
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hφ
  exact ⟨⟨⟨D.realTranslation_mem_rationalInvariants k ha,
    D.realTranslation_mem_levelInvariants k hb⟩,
    D.realTranslation_mem_archimedeanFiniteVectors C hk hc⟩,
    D.realTranslation_mem_centerFiniteVectors C k hd⟩

/-! ### Stability under right translation by `GG(𝔸_f)` -/

/-- Right translation by `GG(𝔸_f)` preserves left `GG(ℚ)`-invariance. -/
theorem finiteTranslation_mem_rationalInvariants (h : D.rationalInvolution.FiniteAdelicPoints)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.rationalInvariants) :
    D.finiteTranslation h φ ∈ D.rationalInvariants := by
  intro γ p
  simp only [finiteTranslation_apply_coe]
  rw [← hφ γ (p.1, p.2 * h)]
  refine congrArg (φ : D.AdelicPoints → ℂ) (Prod.ext rfl ?_)
  change (D.rationalDiagonal γ).2 * p.2 * h = (D.rationalDiagonal γ).2 * (p.2 * h)
  rw [mul_assoc]

omit [IsScalarTower E K A] in
/-- Right translation by `h ∈ GG(𝔸_f)` preserves right invariance under compact open subgroups:
if `φ` is right `L`-invariant then `h φ` is right invariant under `L ∩ h L h⁻¹`. -/
theorem finiteTranslation_mem_levelInvariants (h : D.rationalInvolution.FiniteAdelicPoints)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.levelInvariants) :
    D.finiteTranslation h φ ∈ D.levelInvariants := by
  have := D.finite_rat
  obtain ⟨L, hL⟩ := hφ
  refine ⟨CompactOpenLevel.heckeLevel L L h, fun u hu => ?_⟩
  have hu' : h⁻¹ * u * h ∈ L.subgroup := by
    simpa [MulAut.conj_apply] using hu.2
  rw [← Module.End.mul_apply, ← _root_.map_mul,
    show u * h = h * (h⁻¹ * u * h) by group, _root_.map_mul, Module.End.mul_apply, hL _ hu']

/-- Right translation by `GG(𝔸_f)` as an endomorphism of the `K_∞`-representation. -/
def finiteTranslationArchimedeanIntertwining (h : D.rationalInvolution.FiniteAdelicPoints) :
    (D.archimedeanTranslation C).IntertwiningMap (D.archimedeanTranslation C) where
  toLinearMap := D.finiteTranslation h
  isIntertwining' k := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    exact D.finiteTranslation_mul_realTranslation h k

/-- Right translation by `GG(𝔸_f)` as an endomorphism of the `Z(𝔤_ℂ)`-representation. -/
def finiteTranslationCenterIntertwining (h : D.rationalInvolution.FiniteAdelicPoints) :
    Representation.IntertwiningMap (D.centerAction C).toMonoidHom
      (D.centerAction C).toMonoidHom where
  toLinearMap := D.finiteTranslation h
  isIntertwining' z := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    exact D.finiteTranslation_envelopingAction C h z

/-- **Automorphic forms are stable under right translation by `GG(𝔸_f)`.** -/
theorem finiteTranslation_mem_smoothAutomorphicForms (h : D.rationalInvolution.FiniteAdelicPoints)
    {φ : D.smoothFunctions} (hφ : φ ∈ D.smoothAutomorphicForms C) :
    D.finiteTranslation h φ ∈ D.smoothAutomorphicForms C := by
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hφ
  exact ⟨⟨⟨D.finiteTranslation_mem_rationalInvariants h ha,
    D.finiteTranslation_mem_levelInvariants h hb⟩,
    IsFiniteVector.map (D.finiteTranslationArchimedeanIntertwining C h) hc⟩,
    IsFiniteVector.map (D.finiteTranslationCenterIntertwining C h) hd⟩

/-! ### The actions on automorphic forms -/

/-- An automorphic form as a smooth function. -/
def automorphicToSmooth : D.automorphicForms C →ₗ[ℂ] D.smoothFunctions where
  toFun φ := ⟨φ, ((D.mem_automorphicForms_iff_smooth C φ).mp φ.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem automorphicToSmooth_coe (φ : D.automorphicForms C) :
    ((D.automorphicToSmooth C φ : D.smoothFunctions) : D.AdelicPoints → ℂ) = φ :=
  rfl

theorem automorphicToSmooth_mem (φ : D.automorphicForms C) :
    D.automorphicToSmooth C φ ∈ D.smoothAutomorphicForms C :=
  ((D.mem_automorphicForms_iff_smooth C φ).mp φ.2).2

theorem automorphicToSmooth_injective : Function.Injective (D.automorphicToSmooth C) :=
  fun _ _ h => Subtype.ext (congrArg (fun χ : D.smoothFunctions => (χ : D.AdelicPoints → ℂ)) h)

theorem coe_mem_automorphicForms {φ : D.smoothFunctions} (hφ : φ ∈ D.smoothAutomorphicForms C) :
    (φ : D.AdelicPoints → ℂ) ∈ D.automorphicForms C :=
  ⟨φ, hφ, rfl⟩

/-- An endomorphism of the smooth functions preserving the automorphic forms, restricted to
them. -/
def automorphicOperator (T : Module.End ℂ D.smoothFunctions)
    (hT : ∀ φ ∈ D.smoothAutomorphicForms C, T φ ∈ D.smoothAutomorphicForms C) :
    Module.End ℂ (D.automorphicForms C) where
  toFun φ := ⟨(T (D.automorphicToSmooth C φ) : D.AdelicPoints → ℂ),
    D.coe_mem_automorphicForms C (hT _ (D.automorphicToSmooth_mem C φ))⟩
  map_add' φ ψ := Subtype.ext (by
    change ((T (D.automorphicToSmooth C (φ + ψ)) : D.smoothFunctions) : D.AdelicPoints → ℂ) =
      ((T (D.automorphicToSmooth C φ) + T (D.automorphicToSmooth C ψ) : D.smoothFunctions) :
        D.AdelicPoints → ℂ)
    rw [map_add, map_add])
  map_smul' a φ := Subtype.ext (by
    change ((T (D.automorphicToSmooth C (a • φ)) : D.smoothFunctions) : D.AdelicPoints → ℂ) =
      ((a • T (D.automorphicToSmooth C φ) : D.smoothFunctions) : D.AdelicPoints → ℂ)
    rw [map_smul, map_smul])

@[simp] theorem automorphicToSmooth_automorphicOperator (T : Module.End ℂ D.smoothFunctions)
    (hT : ∀ φ ∈ D.smoothAutomorphicForms C, T φ ∈ D.smoothAutomorphicForms C)
    (φ : D.automorphicForms C) :
    D.automorphicToSmooth C (D.automorphicOperator C T hT φ) = T (D.automorphicToSmooth C φ) :=
  rfl

/-- The action of `𝔤_ℂ` on automorphic forms as a linear map. -/
def automorphicLinear : D.complexLieAlgebra →ₗ[ℂ] Module.End ℂ (D.automorphicForms C) where
  toFun x := D.automorphicOperator C (D.smoothLie C x)
    fun _ hφ => D.smoothLie_mem_smoothAutomorphicForms C x hφ
  map_add' x y := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, LinearMap.add_apply, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, LinearMap.smul_apply, map_smul,
      RingHom.id_apply]

/-- **The action of `𝔤_ℂ` on automorphic forms**, by the right derivatives `R(x)`. -/
def automorphicLie : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (D.automorphicForms C) :=
  { D.automorphicLinear C with
    map_lie' := by
      intro x y
      apply LinearMap.ext
      intro φ
      apply D.automorphicToSmooth_injective C
      have h := LinearMap.congr_fun ((D.smoothLie C).map_lie x y) (D.automorphicToSmooth C φ)
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply] at h ⊢
      simp only [map_sub, automorphicLinear, automorphicToSmooth_automorphicOperator]
      exact h }

@[simp] theorem automorphicToSmooth_automorphicLie (x : D.complexLieAlgebra)
    (φ : D.automorphicForms C) :
    D.automorphicToSmooth C (D.automorphicLie C x φ) =
      D.smoothLie C x (D.automorphicToSmooth C φ) :=
  rfl

/-- **The representation of `K_∞` on automorphic forms** by right translation. -/
def automorphicKAction :
    Representation ℂ (D.archimedeanCentralizer C) (D.automorphicForms C) where
  toFun k := D.automorphicOperator C (D.realTranslation k)
    fun _ hφ => D.realTranslation_mem_smoothAutomorphicForms C k.2 hφ
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, OneMemClass.coe_one, _root_.map_one,
      Module.End.one_apply]
  map_mul' k k' := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, Subgroup.coe_mul, _root_.map_mul,
      Module.End.mul_apply]

@[simp] theorem automorphicToSmooth_automorphicKAction (k : D.archimedeanCentralizer C)
    (φ : D.automorphicForms C) :
    D.automorphicToSmooth C (D.automorphicKAction C k φ) =
      D.realTranslation k (D.automorphicToSmooth C φ) :=
  rfl

/-- **The representation of `GG(𝔸_f)` on automorphic forms** by right translation. -/
def automorphicFiniteAction :
    Representation ℂ D.rationalInvolution.FiniteAdelicPoints (D.automorphicForms C) where
  toFun h := D.automorphicOperator C (D.finiteTranslation h)
    fun _ hφ => D.finiteTranslation_mem_smoothAutomorphicForms C h hφ
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, _root_.map_one, Module.End.one_apply]
  map_mul' h h' := by
    apply LinearMap.ext
    intro φ
    apply D.automorphicToSmooth_injective C
    simp only [automorphicToSmooth_automorphicOperator, _root_.map_mul, Module.End.mul_apply]

@[simp] theorem automorphicToSmooth_automorphicFiniteAction
    (h : D.rationalInvolution.FiniteAdelicPoints) (φ : D.automorphicForms C) :
    D.automorphicToSmooth C (D.automorphicFiniteAction C h φ) =
      D.finiteTranslation h (D.automorphicToSmooth C φ) :=
  rfl

/-- `k R(x) = R(Ad(k) x) k` on automorphic forms, for `k ∈ K_∞`. -/
theorem automorphicKAction_automorphicLie (k : D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) :
    D.automorphicKAction C k * D.automorphicLie C x =
      D.automorphicLie C (D.complexAdjoint (k : D.rationalInvolution.Points ℝ) x) *
        D.automorphicKAction C k := by
  apply LinearMap.ext
  intro φ
  apply D.automorphicToSmooth_injective C
  simp only [Module.End.mul_apply, automorphicToSmooth_automorphicKAction,
    automorphicToSmooth_automorphicLie]
  exact LinearMap.congr_fun (D.realTranslation_smoothLie C k x) (D.automorphicToSmooth C φ)

/-- The `GG(𝔸_f)`-action commutes with the action of `𝔤_ℂ`. -/
theorem automorphicFiniteAction_automorphicLie (h : D.rationalInvolution.FiniteAdelicPoints)
    (x : D.complexLieAlgebra) :
    D.automorphicFiniteAction C h * D.automorphicLie C x =
      D.automorphicLie C x * D.automorphicFiniteAction C h := by
  apply LinearMap.ext
  intro φ
  apply D.automorphicToSmooth_injective C
  simp only [Module.End.mul_apply, automorphicToSmooth_automorphicFiniteAction,
    automorphicToSmooth_automorphicLie]
  exact LinearMap.congr_fun (D.finiteTranslation_smoothLie C h x) (D.automorphicToSmooth C φ)

/-- The `GG(𝔸_f)`-action commutes with the `K_∞`-action. -/
theorem automorphicFiniteAction_automorphicKAction
    (h : D.rationalInvolution.FiniteAdelicPoints) (k : D.archimedeanCentralizer C) :
    D.automorphicFiniteAction C h * D.automorphicKAction C k =
      D.automorphicKAction C k * D.automorphicFiniteAction C h := by
  apply LinearMap.ext
  intro φ
  apply D.automorphicToSmooth_injective C
  simp only [Module.End.mul_apply, automorphicToSmooth_automorphicFiniteAction,
    automorphicToSmooth_automorphicKAction]
  exact LinearMap.congr_fun (D.finiteTranslation_mul_realTranslation h k)
    (D.automorphicToSmooth C φ)

end CentralSimpleUnitaryData

end Langlands.Shimura
