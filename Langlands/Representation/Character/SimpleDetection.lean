import Langlands.Representation.Character.SeparationProof
import Langlands.Algebra.SandwichDimensionBoundProof
import Langlands.Representation.Hecke.CompressedMapEquivalence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detecting a simple representation by its distribution character -/

noncomputable section
namespace Langlands.CharacterSeparation
open MeasureTheory Hecke
universe g v w

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {N : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  (f : A →ₐ[ℂ] Module.End ℂ M) (g : A →ₐ[ℂ] Module.End ℂ N)
  (h : ∀ a, LinearMap.trace ℂ M (f a) = LinearMap.trace ℂ N (g a))

include h in
theorem finrank_of_matching_traces : Module.finrank ℂ M = Module.finrank ℂ N := by
  have t := h 1
  rw [map_one f, map_one g, Module.End.one_eq_id, Module.End.one_eq_id,
    LinearMap.trace_id, LinearMap.trace_id] at t
  exact_mod_cast t

include h in
/-- Transfer surjectivity of a matrix action by the trace pairing. -/
theorem surjective_of_matching_traces (hg : Function.Surjective g) : Function.Surjective f := by
  have hker (x y : A) (he : f x = f y) : g x = g y := by
    let b := Module.finBasis ℂ N
    let T := LinearMap.toMatrix b b
    apply T.injective
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro C
    obtain ⟨D, rfl⟩ := T.surjective C
    obtain ⟨z, rfl⟩ := hg D
    simp only [T, ← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace ℂ b,
      ← map_mul g, ← h, map_mul f, he]
  obtain ⟨u, hu⟩ := g.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hg)
  have hi : Function.Injective (f.toLinearMap.comp u) := by
    intro x y hxy
    have eq := hker (u x) (u y) hxy
    change (g.toLinearMap.comp u) x = (g.toLinearMap.comp u) y at eq
    rwa [hu] at eq
  have hd : Module.finrank ℂ (Module.End ℂ N) = Module.finrank ℂ (Module.End ℂ M) := by
    simp only [Module.End, Module.finrank_linearMap, finrank_of_matching_traces f g h]
  intro B
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi B
  exact ⟨u x, hx⟩

end Algebra

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {W : Type w} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ G W}
  (a : IsAdmissible ρ) (b : IsAdmissible σ)

/-- Equality of traces at all compact open levels. -/
def MatchesCorners : Prop :=
  ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (e : HeckeAlgebra.Corner μ K hK),
    LinearMap.trace ℂ (fixedVectors ρ K.toSubgroup) (cornerAction μ ρ a.1 K hK e) =
      LinearMap.trace ℂ (fixedVectors σ K.toSubgroup) (cornerAction μ σ b.1 K hK e)

theorem matchesCorners_of_distribution_eq
    (eq : Character.distribution μ ρ a = Character.distribution μ σ b) :
    MatchesCorners μ a b := by
  intro K hK e
  rw [← distribution_corner μ ρ a K hK e, ← distribution_corner μ σ b K hK e, eq]

namespace MatchesCorners
variable {μ a b} (t : MatchesCorners μ a b)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
include t in
theorem dimension (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Module.finrank ℂ (fixedVectors ρ K.toSubgroup) =
      Module.finrank ℂ (fixedVectors σ K.toSubgroup) := by
  have := a.2 K
  have := b.2 K
  exact finrank_of_matching_traces (cornerAction μ ρ a.1 K hK)
    (cornerAction μ σ b.1 K hK) (t K hK)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
include t in
theorem fixed_ne_bot_iff (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    fixedVectors ρ K.toSubgroup ≠ ⊥ ↔ fixedVectors σ K.toSubgroup ≠ ⊥ := by
  have := a.2 K
  have := b.2 K
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff_of_free (R := ℂ), ← Module.finrank_pos_iff_of_free (R := ℂ),
    t.dimension K hK]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
include t in
theorem surjective (i : σ.IsIrreducible) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hn : fixedVectors ρ K.toSubgroup ≠ ⊥) :
    Function.Surjective (cornerAction μ ρ a.1 K hK) := by
  have := a.2 K
  have := b.2 K
  apply surjective_of_matching_traces _ (cornerAction μ σ b.1 K hK) (t K hK)
  let _ := cornerModule μ σ b.1 K hK
  have := cornerModule_isScalarTower μ σ b.1 K hK
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ σ b.1 K hK i
    ((t.fixed_ne_bot_iff K hK).mp hn)
  exact SandwichDimensionBound.action_surjective ℂ (HeckeAlgebra.Corner μ K hK)
    (fixedVectors σ K.toSubgroup)

include t in
/-- A single nonzero vector of a subrepresentation generates all vectors
through corners at common compact open levels. -/
theorem irreducible (i : σ.IsIrreducible) : ρ.IsIrreducible := by
  have := nontrivial_of_isIrreducible i
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨U, hU, _, hwU⟩ := exists_compactOpen_fixed a.1 b.1 (0 : V) w
  have hnU := (t.fixed_ne_bot_iff U hU).mpr (Submodule.ne_bot_iff _ |>.mpr ⟨w, hwU, hw⟩)
  obtain ⟨u, _, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnU
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => hu ?_⟩
           eq_bot_or_eq_top := fun S => ?_ }
  · have hm : u ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← e] at hm
    exact (Submodule.mem_bot ℂ).mp hm
  by_cases hS : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.ext hS)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  right
  apply Subrepresentation.ext
  apply top_unique
  intro y _
  obtain ⟨K, hK, hxK, hyK⟩ := exists_compactOpen_fixed a.1 a.1 x y
  let X : fixedVectors ρ K.toSubgroup := ⟨x, hxK⟩
  let Y : fixedVectors ρ K.toSubgroup := ⟨y, hyK⟩
  have hX : X ≠ 0 := fun e => hx0 (congrArg Subtype.val e)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hX
  obtain ⟨e, he⟩ := t.surjective i K hK ((Submodule.ne_bot_iff _).mpr ⟨x, hxK, hx0⟩)
    (ℓ.smulRight Y)
  have heX : cornerAction μ ρ a.1 K hK e X = Y := by
    rw [he, LinearMap.smulRight_apply, hℓ, one_smul]
  let j : S.toRepresentation.IntertwiningMap ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap S.toRepresentation ρ S.toSubmodule.subtype
      (fun _ _ => rfl)
  let x' : fixedVectors S.toRepresentation K.toSubgroup :=
    ⟨⟨x, hx⟩, fun k => Subtype.ext (hxK k)⟩
  have hsm := isSmooth_subrepresentation a.1 S
  have eq := cornerAction_intertwiner μ S.toRepresentation hsm K hK a.1 j e x'
  change _ = cornerAction μ ρ a.1 K hK e X at eq
  rw [heX] at eq
  change Y.val ∈ S.toSubmodule
  rw [← eq]
  exact (cornerAction μ S.toRepresentation hsm K hK e x').val.property

end MatchesCorners

/-- An admissible representation with the distribution character of an
irreducible admissible representation is equivalent to it. -/
theorem nonempty_equiv_of_distribution_eq_simple (i : σ.IsIrreducible)
    (eq : Character.distribution μ ρ a = Character.distribution μ σ b) :
    Nonempty (ρ.Equiv σ) :=
  nonempty_equiv_of_distribution_eq μ a b
    ((matchesCorners_of_distribution_eq μ a b eq).irreducible i) i eq

end Langlands.CharacterSeparation
