import Langlands.Representation.RealReductive.VoganLieHighest

/-! # A Weyl orbit constraint on nonvanishing scalar covariants -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q]
  {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V)
  {H : LieSubalgebra ℂ Q} {X : H}
local notation "U" => UniversalEnvelopingAlgebra ℂ Q
local notation "ZQ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q)

/-- Each proper invariant subspace misses a nonzero invariant subspace. -/
def HasDisjointSubspaces : Prop :=
  ∀ D : Submodule ℂ V, D ≠ ⊤ → (∀ x : Q, ∀ v ∈ D, τ x v ∈ D) →
    ∃ E : Submodule ℂ V, E ≠ ⊥ ∧ Disjoint E D ∧ ∀ x : Q, ∀ v ∈ E, τ x v ∈ E

variable [FiniteDimensional ℂ Q] (hC : IsSplitCartan H) (hX : IsRealRegular H X)
  (B : WeightBasis H)

include hC hX B in
theorem centralSpace_span (hl : LocallyFinite τ) (hd : HasDisjointSubspaces τ) :
    iSup (centralSpace τ) = ⊤ := by
  let _ := hC.isLieAbelian
  by_contra hn
  obtain ⟨E,he,hed,hs⟩ := hd _ hn (by
    intro x v hv
    refine Submodule.iSup_induction (motive := fun w => τ x w ∈ iSup (centralSpace τ))
      _ hv ?_ ?_ ?_
    · intro c w hw
      exact Submodule.mem_iSup_of_mem c (centralSpace_stable τ hw x)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb)
  obtain ⟨μ,v,hv,h⟩ := highest_of_stable τ X hl E he hs
  exact h.1 (Submodule.disjoint_def.mp hed v hv
    (Submodule.mem_iSup_of_mem _ (h.mem_centralSpace hC hX B)))

variable {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  (j : Q →ₗ⁅ℂ⁆ L) (A : LieSubalgebra ℂ L) (χ : Module.Dual ℂ L)

/-- The covariance conditions include the Cartan and kill the opposite
root spaces. The acting algebra stays inside the image of `j`. -/
structure OppositeConditions (X : H) : Prop where
  range : A ≤ j.range
  cartan : ∀ h : H, j h ∈ A
  opposite : ∀ x ∈ positiveRootSubmodule H (-X), j x ∈ A ∧ χ (j x) = 0

variable {j A χ}

include hX in
theorem OppositeConditions.killed_difference (h : OppositeConditions j A χ X)
    (ν : Module.Dual ℂ H) (hν : ∀ t : H, χ (j t) = ν t) (z : ZQ) :
    KilledByCovariants j A χ
      (z.val - algebraMap ℂ U (highestWeightParameterCharacter hC (ν + B.rho X) z)) := by
  intro f hf
  let T : U →ₐ[ℂ] Module.End ℂ U := Algebra.lsmul ℂ ℂ U
  have hp : ∀ x ∈ positiveRootSubmodule H (-X), ∀ v, f (T (ι ℂ x) v) = 0 := by
    intro x hx v
    obtain ⟨ha,hχ⟩ := h.opposite x hx
    change f (ι ℂ x * v) = 0
    rw [hf _ ha,hχ,zero_mul]
  have ht : ∀ t : H, ∀ v, f (T (ι ℂ (t : Q)) v) = ν t * f v := by
    intro t v
    change f (ι ℂ (t : Q) * v) = ν t * f v
    rw [hf _ (h.cartan t),hν]
  have he := transpose_eigen_center hC hX.neg B ν T f hp ht z 1
  change f (z.val * 1) = _ at he
  rw [mul_one,B.rho_neg hC,sub_neg_eq_add] at he
  rw [map_sub,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,he,sub_self]

variable [FiniteDimensional ℂ L] {C}

include hC hX in
/-- A nonzero class for opposite-root covariants forces the shifted weight
into the Weyl orbit of a shifted highest weight in the restricted module. -/
theorem OppositeConditions.weyl_of_not_acyclic (h : OppositeConditions j A χ X)
    (hi : Function.Injective j) (hl : LocallyFinite (π.comp j))
    (hd : HasDisjointSubspaces (π.comp j))
    (ν : Module.Dual ℂ H) (hν : ∀ t : H, χ (j t) = ν t) (hn : ¬ C.Acyclic A χ) :
    ∃ μ : Module.Dual ℂ H, (∃ v, IsHighest (π.comp j) X μ v) ∧
      ∃ s : rootReflectionGroup H, s.val (μ + B.rho X) = ν + B.rho X := by
  let _ := hC.isLieAbelian
  have ht := centralSpace_span (π.comp j) hC hX B hl hd
  obtain ⟨c,hc,hz⟩ := C.centralSpace_of_not_acyclic j hi h.range ht hn
  obtain ⟨μ,v,hv,hm⟩ := highest_of_stable (π.comp j) X hl (centralSpace (π.comp j) c) hc
    (fun x _ hw => centralSpace_stable _ hw x)
  refine ⟨μ,⟨v,hm⟩,(highestWeightParameterCharacter_eq_iff hC _ _).mp ?_⟩
  have he : ∀ z : ZQ, highestWeightParameterCharacter hC (μ + B.rho X) z = c z := by
    intro z
    apply smul_left_injective ℂ hm.1
    exact ((mem_centralSpace _).mp (hm.mem_centralSpace hC hX B) z).symm.trans
      ((mem_centralSpace _).mp hv z)
  apply AlgHom.ext
  intro z
  let b := highestWeightParameterCharacter hC (ν + B.rho X) z
  have h0 := hz (z - algebraMap ℂ ZQ b) (h.killed_difference hC hX B ν hν z)
  rw [← he,map_sub,AlgHom.commutes,sub_eq_zero] at h0
  exact h0

end Langlands.RealReductive.VoganLieResolution
