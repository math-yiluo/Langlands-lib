import Langlands.Representation.RealReductive.DerivedCentreProduct
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootCharacterDuality

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G]
local notation "𝔡" => R.derivedReductive.lieAlgebra
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra

/-- The inverse image of a Lie subalgebra in the derived group. -/
def derivedCompactCartan (t : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ 𝔡 :=
  t.comap R.derivedInclusion

variable {t : LieSubalgebra ℝ R.lieAlgebra} (h : R.IsCompactCartan t)
local notation "𝔟" => R.derivedCompactCartan t

/-- Inclusion of the derived Cartan. -/
def derivedCompactInclusion (t : LieSubalgebra ℝ R.lieAlgebra) :
    R.derivedCompactCartan t →ₗ[ℝ] t :=
  (R.derivedInclusion.toLinearMap.comp (R.derivedCompactCartan t).incl.toLinearMap).codRestrict _
    fun X => X.2

/-- Projection of a compact Cartan along the Lie centre. -/
def derivedCompactProjection (h : R.IsCompactCartan t) : t →ₗ[ℝ] 𝔟 :=
  (R.derivedProjection.toLinearMap.comp t.incl.toLinearMap).codRestrict _ fun X => by
    change R.derivedInclusion (R.derivedProjection X) ∈ t
    simpa only [sub_sub_cancel] using t.sub_mem X.2
      (center_le_cartan h.1 (R.derivedProjection_remainder X))

@[simp] theorem derivedCompactProjection_inclusion (X : 𝔟) :
    R.derivedCompactProjection h (R.derivedCompactInclusion t X) = X :=
  Subtype.ext (R.derivedProjection_inclusion X)

include h in
theorem isCompactCartan_derivedCompactCartan : R.derivedReductive.IsCompactCartan 𝔟 := by
  have := R.isLieAbelian_of_isCartanSubalgebra h.1
  have : IsLieAbelian 𝔟 := by
    refine ⟨fun X Y => Subtype.ext (R.derivedInclusion_injective ?_)⟩
    change R.derivedInclusion ⁅(X : 𝔡), (Y : 𝔡)⁆ = R.derivedInclusion 0
    rw [LieHom.map_lie, map_zero]
    exact congrArg (fun Z : t => (Z : R.lieAlgebra)) (trivial_lie_zero t t
      (R.derivedCompactInclusion t X) (R.derivedCompactInclusion t Y))
  refine ⟨⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩, fun _ hx => h.2 hx⟩
  intro X hx
  change R.derivedInclusion X ∈ t
  have ht : t.IsCartanSubalgebra := h.1
  rw [← ht.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  intro Y hy
  have he := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp
    (R.derivedProjection_remainder Y) (R.derivedInclusion X)
  rw [lie_sub, sub_eq_zero] at he
  rw [he, ← LieHom.map_lie]
  exact ((𝔟).mem_normalizer_iff X).mp hx _ (R.derivedCompactProjection h ⟨Y, hy⟩).2

/-- Addition of the derived Cartan and the centre. -/
def derivedCompactEquiv (h : R.IsCompactCartan t) : (𝔟 × 𝔷) ≃ₗ[ℝ] t := by
  let f : (𝔟 × 𝔷) →ₗ[ℝ] t := (R.derivedCompactInclusion t).coprod
    ((𝔷).incl.toLinearMap.codRestrict _ fun Z => center_le_cartan h.1 Z.2)
  apply LinearEquiv.ofBijective f
  constructor
  · rintro ⟨X,Z⟩ ⟨Y,W⟩ he
    have he' : R.derivedCentreLieEquiv (X.val,Z) = R.derivedCentreLieEquiv (Y.val,W) :=
      congrArg (fun U : t => (U : R.lieAlgebra)) he
    obtain ⟨hx,hz⟩ := Prod.mk.inj (R.derivedCentreLieEquiv.injective he')
    exact Prod.ext (Subtype.ext hx) hz
  · intro X
    exact ⟨(R.derivedCompactProjection h X, ⟨_, R.derivedProjection_remainder X⟩),
      Subtype.ext (add_sub_cancel _ _)⟩

theorem derivedCompactEquiv_apply (X : 𝔟) (Z : 𝔷) :
    (R.derivedCompactEquiv h (X,Z) : R.lieAlgebra) = R.derivedInclusion X + Z.val := rfl

theorem derivedInclusion_trace_center (X : 𝔡) {Z : R.lieAlgebra} (hz : Z ∈ 𝔷) :
    R.lieAlgebraTraceForm (R.derivedInclusion X) Z = 0 := by
  have hd : R.derivedInclusion X ∈ Submodule.span ℝ
      {m | ∃ x ∈ (⊤ : LieIdeal ℝ R.lieAlgebra), ∃ n ∈ (⊤ : LieIdeal ℝ R.lieAlgebra),
        ⁅x, n⁆ = m} := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span', ← R.derivedProjection_inclusion X]
    exact (R.derivedLieProjection (R.derivedInclusion X)).2
  generalize R.derivedInclusion X = Y at hd ⊢
  induction hd using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x, -, y, -, rfl⟩ := hm
    rw [R.lieAlgebraTraceForm_lie_left,
      (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp hz x, map_zero, neg_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

theorem derivedCompact_rootPairing (lam : t →ₗ[ℝ] ℂ) (α : 𝔟 →ₗ[ℝ] ℂ) :
    R.rootPairing t lam (α.comp (R.derivedCompactProjection h)) =
      R.derivedReductive.rootPairing 𝔟 (lam.comp (R.derivedCompactInclusion t)) α := by
  let H := R.derivedReductive.corootVector 𝔟 α
  have hd := R.isCompactCartan_derivedCompactCartan h
  have hh := R.derivedReductive.isCorootVector_corootVector 𝔟
    (R.derivedReductive.existsUnique_isCorootVector hd.1 α).exists
  let β := α.comp (R.derivedCompactProjection h)
  have he : R.corootVector t β = R.derivedCompactInclusion t H := by
    have hu := R.existsUnique_isCorootVector h.1 β
    apply hu.unique (R.isCorootVector_corootVector t hu.exists)
    intro X
    have hz := R.derivedInclusion_trace_center H (R.derivedProjection_remainder X)
    rw [map_sub, sub_eq_zero] at hz
    rw [R.lieAlgebraTraceForm_apply, R.lieAlgebraTraceForm_apply, regularTrace_apply,
      regularTrace_apply] at hz
    unfold traceForm
    rw [show ((R.derivedCompactInclusion t H : R.lieAlgebra) : A) =
      (R.derivedInclusion H : A) from rfl, hz]
    exact hh (R.derivedCompactProjection h X)
  exact congrArg (fun Y => (lam Y).im) he

end Langlands.RealReductive.RealReductiveGroup
