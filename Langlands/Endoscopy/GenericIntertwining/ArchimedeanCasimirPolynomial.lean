import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothAnnihilator

/-! # Polynomial identities for the regular trace Casimir on smooth vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module _root_.Polynomial

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (π : HilbertRepresentation.{v,b} G)

local notation "V" => HilbertSmooth R π
local notation "A" => HilbertSmooth.action R π
local notation "D" => HilbertSmooth.operator R π

section Hom

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  (d : R.lieAlgebra →ₗ[ℝ] End ℂ E)

local notation "H" => E →ₗ[ℂ] V
local notation "Δ" => smoothHomDerivative R π d

/-- The Hom derivative as a real linear function of its Lie algebra argument. -/
def smoothHomLie : R.lieAlgebra →ₗ[ℝ] End ℂ (H) where
  toFun := Δ
  map_add' X Y := by
    have h (x : V) : D (X + Y) x = D X x + D Y x :=
      (HilbertSmooth.toSmooth R π).injective (Subtype.ext
        (lieDerivativeFrechet_add_left (HilbertSmooth.toSmooth R π x).2 X Y))
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro e
    simp only [smoothHomDerivative, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, h, map_add]
    abel
  map_smul' c X := by
    have h (x : V) : D (c • X) x = (c : ℂ) • D X x :=
      (HilbertSmooth.toSmooth R π).injective (Subtype.ext
        (lieDerivativeFrechet_smul_left (HilbertSmooth.toSmooth R π x).2 c X))
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro e
    simp only [smoothHomDerivative, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, h, map_smul, RingHom.id_apply]
    rw [LinearMap.map_smul_of_tower, Complex.coe_smul, smul_sub]

variable (ε : Representation ℂ G E)
  (hd : ∀ (g : G) (X : R.lieAlgebra) (e : E), d (R.adjoint g X) (ε g e) = ε g (d X e))

include hd in
theorem smoothHomDerivative_action (g : G) (X : R.lieAlgebra) (f : H) :
    Δ X (ε.linHom (A) g f) = ε.linHom (A) g (Δ (R.adjoint g⁻¹ X) f) := by
  apply LinearMap.ext
  intro e
  simp only [smoothHomDerivative, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Representation.linHom_apply, HilbertSmooth.operator_action,
    hd, map_sub]

include hd in
theorem smoothHomCasimir_action (g : G) (f : H) :
    smoothHomCasimir R π d (ε.linHom (A) g f) = ε.linHom (A) g (smoothHomCasimir R π d f) := by
  have ht := R.traceCasimirOperator_adjoint (smoothHomLie R π d) g⁻¹
  change ∑ i, Δ (R.adjoint g⁻¹ (R.regularTraceBasis i)) *
      Δ (R.adjoint g⁻¹ (R.regularTraceDual i)) = smoothHomCasimir R π d at ht
  conv => lhs; unfold smoothHomCasimir
  conv => rhs; rw [← ht]
  simp only [LinearMap.sum_apply, End.mul_apply, smoothHomDerivative_action R π d ε hd, map_sum]

include hd in
/-- A monic annihilator of the smooth Hom Casimir for a finite-dimensional
source with continuous coefficients and covariant differential. -/
theorem exists_monic_smoothHomCasimir [FiniteDimensional ℂ E]
    (hε : ∀ (e : E) (l : E →ₗ[ℂ] ℂ), Continuous fun g => l (ε g e))
    (hirr : π.IsIrreducible) (hπ : π.IsUnitary) :
    ∃ p : ℂ[X], p.Monic ∧ aeval (smoothHomCasimir R π d) p = 0 :=
  exists_monic_of_smoothAdjointTests R π hirr hπ ε hε _
    (smoothHomCasimir_action R π d ε hd) (aeval_mem_smoothAdjointTests R π hπ d)

end Hom

/-- Trivial one-dimensional source, evaluated at the unit vector. -/
theorem exists_monic_smoothTraceCasimir (hirr : π.IsIrreducible) (hπ : π.IsUnitary) :
    ∃ p : ℂ[X], p.Monic ∧ aeval (smoothTraceCasimir R π) p = 0 := by
  let d : R.lieAlgebra →ₗ[ℝ] End ℂ ℂ := 0
  let ε := Representation.trivial ℂ G ℂ
  obtain ⟨p, hp, h⟩ := exists_monic_smoothHomCasimir R π d ε
    (fun _ _ _ => by simp [d]) (fun _ _ => by
      simp only [ε, Representation.trivial_apply]
      exact continuous_const) hirr hπ
  let L : (ℂ →ₗ[ℂ] V) →ₗ[ℂ] V := LinearMap.applyₗ 1
  have hL (f : ℂ →ₗ[ℂ] V) :
      L (smoothHomCasimir R π d f) = smoothTraceCasimir R π (L f) := by
    simp [L, smoothHomCasimir, smoothTraceCasimir, LinearMap.sum_apply, End.mul_apply,
      smoothHomDerivative, d]
  refine ⟨p, hp, LinearMap.ext fun x => ?_⟩
  let f := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight x
  have hx : L f = x := by simp [L, f]
  have h' := map_aeval_apply_of_intertwines L _ _ hL p f
  rw [h, hx, LinearMap.zero_apply, map_zero] at h'
  exact h'.symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
