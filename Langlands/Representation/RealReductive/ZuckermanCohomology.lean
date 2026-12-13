import Langlands.Representation.RealReductive.ZuckermanInsertion
import Langlands.Representation.Archimedean.GKModulePi

/-! # The pair module on relative cohomology of representative functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Maps

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} {σ : L →ₗ⁅ℂ⁆ Module.End ℂ N}
  (t : LieSubalgebra ℂ L) (q : ℕ) (T : M →ₗ[ℂ] N)
  (hT : ∀ X m, σ X (T m) = T (π X m))

include hT in
theorem postcompose_relative {f : L [⋀^Fin q]→ₗ[ℂ] M} (hf : f ∈ relativeCochains π t q) :
    T.compAlternatingMap f ∈ relativeCochains σ t q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hx => ?_, fun Y hY x => ?_⟩
  · simp [hf.1 x i hx]
  · simp only [LinearMap.compAlternatingMap_apply, hT, hf.2 Y hY x, map_sum]

include hT in
theorem differential_postcompose (f : L [⋀^Fin q]→ₗ[ℂ] M) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential σ q (T.compAlternatingMap f) x =
      T (chevalleyEilenbergDifferential π q f x) := by
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
    map_add, map_sum, map_zsmul, hT]

/-- The cocycle map induced by a Lie intertwiner. -/
def onCocycles (hT : ∀ X m, σ X (T m) = T (π X m)) :
    relativeCocycles π t q →ₗ[ℂ] relativeCocycles σ t q :=
  ((T.compAlternatingMapₗ ℂ).comp (relativeCocycles π t q).subtype).codRestrict _ (by
    intro z
    refine ⟨postcompose_relative t q T hT z.property.1, ?_⟩
    change chevalleyEilenbergDifferential σ q (T.compAlternatingMap z.val) = 0
    funext x
    rw [differential_postcompose q T hT, LinearMap.mem_ker.mp z.property.2]
    exact T.map_zero)

@[simp] theorem onCocycles_apply (z : relativeCocycles π t q) (x : Fin q → L) :
    (onCocycles t q T hT z).val x = T (z.val x) := rfl

theorem onCocycles_mem {z : relativeCocycles π t q} (hz : z ∈ relativeCoboundaries π t q) :
    onCocycles t q T hT z ∈ relativeCoboundaries σ t q := by
  cases q with
  | zero =>
    rw [relativeCoboundaries, Submodule.mem_bot] at hz ⊢
    rw [hz, map_zero]
  | succ q =>
    obtain ⟨w, hw, hd⟩ := hz
    refine ⟨T.compAlternatingMap w, postcompose_relative t q T hT hw, ?_⟩
    funext x
    rw [differential_postcompose q T hT, congrFun hd x]
    rfl

/-- The map induced on relative Lie algebra cohomology by a Lie intertwiner. -/
def onCohomology (hT : ∀ X m, σ X (T m) = T (π X m)) :
    relativeLieAlgebraCohomology π t q →ₗ[ℂ] relativeLieAlgebraCohomology σ t q :=
  (relativeCoboundaries π t q).mapQ (relativeCoboundaries σ t q) (onCocycles t q T hT)
    (fun _ hz => onCocycles_mem t q T hT hz)

@[simp] theorem onCohomology_mk (z : relativeCocycles π t q) :
    onCohomology t q T hT (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (onCocycles t q T hT z) := rfl

theorem onCohomology_mkQ (z : relativeCocycles π t q) :
    onCohomology t q T hT ((relativeCoboundaries π t q).mkQ z) =
      (relativeCoboundaries σ t q).mkQ (onCocycles t q T hT z) := rfl

theorem cocycles_ext {z w : relativeCocycles π t q} (h : ∀ x, z.val x = w.val x) : z = w :=
  Subtype.ext (AlternatingMap.ext h)

end Maps

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra
variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]
variable (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)

/-- Relative cohomology of representative functions with the diagonal Lie action. -/
abbrev space := relativeLieAlgebraCohomology (diagonal ρ) t q

section Induced

variable {L' M H : Type*} [LieRing L'] [LieAlgebra ℂ L'] [AddCommGroup M] [Module ℂ M]
  {π : L' →ₗ⁅ℂ⁆ Module.End ℂ M} (s : LieSubalgebra ℂ L')

/-- The action of a commuting group on relative cohomology. -/
def inducedGroup [Group H] (τ : Representation ℂ H M)
    (h : ∀ Y g m, π Y (τ g m) = τ g (π Y m)) :
    Representation ℂ H (relativeLieAlgebraCohomology π s q) where
  toFun g := onCohomology s q (τ g) (fun X => h X g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    rw [onCohomology_mkQ, Module.End.one_apply]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun y => by simp
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [Module.End.mul_apply, onCohomology_mkQ]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun y => by simp

/-- The action of a commuting Lie algebra on relative cohomology. -/
def inducedLie [LieRing H] [LieAlgebra ℂ H] (τ : H →ₗ⁅ℂ⁆ Module.End ℂ M)
    (h : ∀ Y X m, π Y (τ X m) = τ X (π Y m)) :
    H →ₗ⁅ℂ⁆ Module.End ℂ (relativeLieAlgebraCohomology π s q) where
  toFun X := onCohomology s q (τ X) (fun Y => h Y X)
  map_add' X Y := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [LinearMap.add_apply, onCohomology_mkQ, ← map_add]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun y => by simp
  map_smul' c X := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [RingHom.id_apply, LinearMap.smul_apply, onCohomology_mkQ, ← map_smul]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun y => by simp
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, onCohomology_mkQ,
      ← map_sub]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun y => by simp [Ring.lie_def]

variable [Group H] {I : Type*} [LieRing I] [LieAlgebra ℂ I]
  {τ : Representation ℂ H M} {d : I →ₗ⁅ℂ⁆ Module.End ℂ M}
  (hτ : ∀ Y g m, π Y (τ g m) = τ g (π Y m)) (hd : ∀ Y X m, π Y (d X m) = d X (π Y m))

theorem inducedGroup_mkQ (g : H) (z : relativeCocycles π s q) :
    inducedGroup q s τ hτ g ((relativeCoboundaries π s q).mkQ z) =
      (relativeCoboundaries π s q).mkQ (onCocycles s q (τ g) (fun Y => hτ Y g) z) := rfl

theorem inducedLie_mkQ (X : I) (z : relativeCocycles π s q) :
    inducedLie q s d hd X ((relativeCoboundaries π s q).mkQ z) =
      (relativeCoboundaries π s q).mkQ (onCocycles s q (d X) (fun Y => hd Y X) z) := rfl

theorem induced_covariance (g : H) (X Y : I) (h : ∀ m, τ g (d X m) = d Y (τ g m))
    (x : relativeLieAlgebraCohomology π s q) :
    inducedGroup q s τ hτ g (inducedLie q s d hd X x) =
      inducedLie q s d hd Y (inducedGroup q s τ hτ g x) := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  simp only [inducedGroup_mkQ, inducedLie_mkQ]
  apply congrArg (relativeCoboundaries π s q).mkQ
  exact cocycles_ext s q fun y => h _

/-- A commuting pair action descends to relative Lie algebra cohomology. The Lie algebra
on which cochains are evaluated is finite dimensional. -/
theorem isGKModule_induced [FiniteDimensional ℂ L'] [TopologicalSpace H]
    (P : HarishChandraPair H I) (h : P.IsGKModule τ d) :
    P.IsGKModule (inducedGroup q s τ hτ) (inducedLie q s d hd) := by
  let b := Module.finBasis ℂ L'
  let J := Fin q → Fin (Module.finrank ℂ L')
  let e : relativeCocycles π s q →ₗ[ℂ] (J → M) := {
    toFun z j := z.val fun i => b (j i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have he : Function.Injective e := by
    intro z w hzw
    exact Subtype.ext (Module.Basis.ext_alternating b fun j _ => congrFun hzw j)
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let p := (relativeCoboundaries π s q).mkQ.comp r
  let τ' := piRepresentation (V := fun _ : J => M) (fun _ => τ)
  let d' := piLieAction (V := fun _ : J => M) (fun _ => d)
  have h' : P.IsGKModule τ' d' := IsGKModule.pi P (fun _ => h)
  have hG (g : H) (z : relativeCocycles π s q) :
      inducedGroup q s τ hτ g ((relativeCoboundaries π s q).mkQ z) = p (τ' g (e z)) := by
    rw [inducedGroup_mkQ]
    exact congrArg (relativeCoboundaries π s q).mkQ
      (LinearMap.congr_fun hr (onCocycles s q (τ g) (fun Y => hτ Y g) z)).symm
  have hD (X : I) (z : relativeCocycles π s q) :
      inducedLie q s d hd X ((relativeCoboundaries π s q).mkQ z) = p (d' X (e z)) := by
    rw [inducedLie_mkQ]
    exact congrArg (relativeCoboundaries π s q).mkQ
      (LinearMap.congr_fun hr (onCocycles s q (d X) (fun Y => hd Y X) z)).symm
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hX x ℓ => ?_,
    fun g X => induced_covariance q s hτ hd g X _ (h.2.2.2 g X)⟩
  · obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    have : Module.Finite ℂ (FiniteVectors.orbitSpan τ' (e z)) := h'.1 _
    have hle : FiniteVectors.orbitSpan (inducedGroup q s τ hτ)
        ((relativeCoboundaries π s q).mkQ z) ≤ (FiniteVectors.orbitSpan τ' (e z)).map p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact ⟨_, FiniteVectors.action_mem_orbitSpan τ' g (e z), (hG g z).symm⟩
    exact Submodule.finiteDimensional_of_le hle
  · obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [hG]
    exact h'.2.1 (e z) (ℓ.comp p)
  · obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
    simp only [hG, hD]
    exact h'.2.2.1 γ X hX (e z) (ℓ.comp p)

theorem inducedLie_eq_of_coboundary {I' : Type*} [LieRing I'] [LieAlgebra ℂ I']
    {d' : I' →ₗ⁅ℂ⁆ Module.End ℂ M} (hd' : ∀ Y X m, π Y (d' X m) = d' X (π Y m)) (X : I) (Y : I')
    (h : ∀ z w : relativeCocycles π s q, (∀ x, w.val x = d X (z.val x) - d' Y (z.val x)) →
      w ∈ relativeCoboundaries π s q) : inducedLie q s d hd X = inducedLie q s d' hd' Y := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  rw [inducedLie_mkQ, inducedLie_mkQ, ← sub_eq_zero, ← map_sub]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h z _ (fun _ => rfl)

end Induced

/-- Right translation on cohomology. -/
def groupAction : Representation ℂ K (space ρ t q) :=
  inducedGroup q t (rightAction R V) (diagonal_rightAction ρ)

/-- The adjoint-twisted full Lie algebra action on cohomology. -/
def lieAction : L →ₗ⁅ℂ⁆ Module.End ℂ (space ρ t q) :=
  inducedLie q t (twisted ρ) (diagonal_twisted ρ)

/-- The two compact Lie actions agree on relative cohomology. -/
theorem lieAction_compact (X : 𝔨) :
    lieAction ρ t q X = inducedLie q t (rightLie R V) (diagonal_rightLie ρ) X :=
  inducedLie_eq_of_coboundary q t (diagonal_twisted ρ) (diagonal_rightLie ρ) X.val X
    (twisted_sub_rightLie_mem_relativeCoboundaries ρ X)

/-- The pair module on relative Lie algebra cohomology of representative functions,
with the right compact action and twisted Lie action. -/
abbrev pairModule : ModuleRep R.harishChandraPair where
  Space := space ρ t q
  groupAction := groupAction ρ t q
  lieAction := lieAction ρ t q
  isGKModule := by
    have h := isGKModule_induced q t (diagonal_rightAction ρ) (diagonal_rightLie ρ)
      R.compactPair (rightModule R V).isGKModule
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · intro γ X hX x ℓ
      let Y : 𝔨 := ⟨X, R.harishChandraPair_isCompatible.tangent_mem_kAlgebra γ X hX⟩
      change HasDerivAt _ (ℓ (lieAction ρ t q Y x)) 0
      rw [lieAction_compact]
      exact h.2.2.1 γ Y hX x ℓ
    · intro g X x
      exact induced_covariance q t (diagonal_rightAction ρ) (diagonal_twisted ρ)
        g X (R.pairAdjoint g X) (rightAction_twisted ρ g X) x

end Langlands.RealReductive.Zuckerman
