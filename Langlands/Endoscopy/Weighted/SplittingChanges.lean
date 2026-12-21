import Langlands.Endoscopy.Weighted.RootOrbitChange

/-! # Products of splitting changes and asymmetric orbits -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Principal RootCharacter

variable {Γ W U V U' V' : Type*} [Group Γ] [TopologicalSpace Γ] [Group W]
  [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V'] {D : TorusComplex W U' V'}
  {z : (W → U') × V'}

section
variable (C : TorusComplex Γ U V)

/-- Locally constant cocycles with values in the kernel of the differential. -/
def splittingChanges : Subgroup (Γ → U) where
  carrier := {f | IsLocallyConstant f ∧ (∀ σ τ, f (σ * τ) = f σ * C.act₀ σ (f τ)) ∧
    ∀ σ, C.d (f σ) = 1}
  one_mem' := ⟨IsLocallyConstant.one, by simp, by simp⟩
  mul_mem' := by
    rintro f g ⟨hf, hcf, hdf⟩ ⟨hg, hcg, hdg⟩
    refine ⟨hf.mul hg, fun σ τ => ?_, fun σ => ?_⟩
    · simp only [Pi.mul_apply, hcf, hcg, map_mul]
      ac_rfl
    · simp [hdf, hdg]
  inv_mem' := by
    rintro f ⟨hf, hc, hd⟩
    exact ⟨hf.inv, by simp [hc, mul_comm], by simp [hd]⟩

variable {C} (reg : ∀ f : Γ → U, IsLocallyConstant f → C.regular f)

include reg in
theorem splittingChanges.cycle (x : splittingChanges C) : C.IsCycle (x.val, 1) :=
  ⟨reg _ x.property.1, x.property.2.1, fun σ => by simp [x.property.2.2]⟩

/-- Specialize the first variable of the pairing to splitting changes. -/
def pairChange (reg : ∀ f : Γ → U, IsLocallyConstant f → C.regular f)
    (P : TorusComplex.Pairing C D) (hz : D.IsCycle z) : splittingChanges C →* ℂˣ :=
  MonoidHom.mk' (fun x => P.pair (x.val, 1) z) fun x y => by
    have he : ((x * y).val, (1 : V)) = (x.val, (1 : V)) * (y.val, 1) := by
      exact Prod.ext rfl (one_mul _).symm
    rw [he]
    exact P.mul_left _ _ _ (splittingChanges.cycle reg x) (splittingChanges.cycle reg y)
      (he ▸ splittingChanges.cycle reg (x * y)) hz

theorem pairChange_boundary (P : TorusComplex.Pairing C D) (hz : D.IsCycle z)
    (x : splittingChanges C) (u : U) (h : (x.val, 1) = C.boundary u) :
    pairChange reg P hz x = 1 := by
  have h₁ : C.IsCycle 1 := splittingChanges.cycle reg 1
  have hx : C.IsCycle (1 * C.boundary u) := by
    rw [one_mul, ← h]
    exact splittingChanges.cycle reg x
  have he := P.change_left 1 z u h₁ hz hx
  rw [one_mul, ← h] at he
  exact he.trans (map_one (pairChange reg P hz))
end

namespace RootOrbitUnits
open Langlands.Algebra.SeparableTensor
variable {F K L : Type} [Field F] [Field K] [Algebra F K] [NormedField L] [Algebra F L]
  [FiniteDimensional F L] {C : TorusComplex Gal(K/F) U V}
  {τ : Gal(L/F)}

/-- The inversion product of a symmetric orbit as a splitting change. -/
def Coroot.change [Algebra L K] [IsScalarTower F L K] [IsGalois L K] [Normal F K]
    (r : Coroot τ C) (hτ : Function.Involutive τ) (g : Gauge τ K)
    (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f)
    (x : fixedUnits τ.toRingEquiv) : splittingChanges C := by
  let j := r.kernelMap hτ g reg
  let δ := (sequence τ hτ g).delta x⁻¹
  have hl : IsLocallyConstant δ.val := (sequence τ hτ g).delta_lc _
  refine ⟨r.inversionProduct g x, ?_⟩
  have he : r.inversionProduct g x = j.incl ∘ δ.val :=
    (congrArg Prod.fst (r.push_eq hτ g reg x)).symm
  rw [he]
  exact ⟨hl.comp _, (j.cycle δ hl).2.1, fun σ => j.killed _⟩

/-- For two distinct opposite orbits, index the coroots by one of them.
The other orbit contributes the inverse cocharacters. -/
structure AsymmetricCoroot (F L K : Type) [Field F] [NormedField L] [Field K]
    [Algebra F L] [Algebra F K] (C : TorusComplex Gal(K/F) U V) where
  eval : (L →ₐ[F] K) → Kˣ →* U
  conjugate : ∀ (σ : Gal(K/F)) i a,
    eval (σ.toAlgHom.comp i) (Units.map σ.toMonoidHom a) = C.act₀ σ (eval i a)
  fixed : ∀ i a, C.d (eval i a) = 1

namespace AsymmetricCoroot
variable (r : AsymmetricCoroot F L K C) (pos : Set (L →ₐ[F] K))

def product (y : RootOrbitUnits F L K) : U := ∏ i, r.eval i (coord y i)

theorem product_smul (σ : Gal(K/F)) (y : RootOrbitUnits F L K) :
    r.product (σ • y) = C.act₀ σ (r.product y) := by
  rw [product, product, map_prod]
  symm
  refine Fintype.prod_equiv (embeddingPermutation F L K σ) _ _ fun i => ?_
  have he : coord (σ • y) (σ.toAlgHom.comp i) = Units.map σ.toMonoidHom (coord y i) :=
    Units.ext (coord_smul_comp σ y i)
  rw [embeddingPermutation_apply, he, r.conjugate]

def negativePart (x : Lˣ) : RootOrbitUnits F L K :=
  coord.symm fun i => if i ∈ pos then 1 else Units.map i.toMonoidHom x

/-- The positive roots that change sign may belong to either of the two orbits. -/
def inversionProduct (x : Lˣ) (σ : Gal(K/F)) : U :=
  ∏ i, if i ∈ pos then
    (if σ.symm.toAlgHom.comp i ∈ pos then 1 else r.eval i (Units.map i.toMonoidHom x))
  else (if σ.symm.toAlgHom.comp i ∈ pos then (r.eval i (Units.map i.toMonoidHom x))⁻¹ else 1)

theorem boundary (x : Lˣ) : (r.inversionProduct pos x, 1) =
    C.boundary (r.product (negativePart pos x)) := by
  refine Prod.ext (funext fun σ => ?_) ?_
  · change _ = (r.product _)⁻¹ * C.act₀ σ (r.product _)
    rw [← r.product_smul, product, product, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h : coord (σ • negativePart pos x) i =
        if σ.symm.toAlgHom.comp i ∈ pos then 1 else Units.map i.toMonoidHom x := by
      apply Units.ext
      rw [coord_smul, negativePart, MulEquiv.apply_symm_apply]
      split <;> simp
    rw [h, negativePart, MulEquiv.apply_symm_apply]
    by_cases hi : i ∈ pos <;> by_cases hj : σ.symm.toAlgHom.comp i ∈ pos <;> simp [hi, hj]
  · change 1 = C.d (r.product _)
    simp [product, r.fixed]

variable [Algebra.IsAlgebraic F K]

def change (x : Lˣ) : splittingChanges C := by
  let y := negativePart pos x
  let u := r.product y
  have h : r.inversionProduct pos x = fun σ => u⁻¹ * C.act₀ σ u :=
    congrArg Prod.fst (r.boundary pos x)
  refine ⟨r.inversionProduct pos x, ?_⟩
  rw [h]
  refine ⟨?_, fun σ τ => ?_, fun σ => ?_⟩
  · simp only [u, ← r.product_smul]
    exact (action_lc y).comp (fun a => (r.product y)⁻¹ * r.product a)
  · simp [map_mul, mul_assoc]
  · have hu : C.d u = 1 := (congrArg Prod.snd (r.boundary pos x)).symm
    simp [C.equivariant, hu]

theorem pair_change (reg : ∀ f : Gal(K/F) → U, IsLocallyConstant f → C.regular f)
    (P : TorusComplex.Pairing C D) (hz : D.IsCycle z) (x : Lˣ) :
    pairChange reg P hz (r.change pos x) = 1 :=
  pairChange_boundary reg P hz _ _ (r.boundary pos x)
end AsymmetricCoroot
end RootOrbitUnits
end Langlands.Endoscopy.Weighted
