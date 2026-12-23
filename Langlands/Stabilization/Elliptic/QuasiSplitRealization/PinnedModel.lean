import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixDual
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PointComparison

/-! # A dual model from a pinned representation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedRepresentation

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {hH : IsConnectedReductive H}
    {a₀ : Choice F H} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
    (R : PinnedRepresentation L hH a₀)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

theorem injective : Function.Injective R.rep.rationalMatrix := by
  have : IsClosedImmersion R.rep.hom.hom.left := R.closed
  have : Mono R.rep.hom.hom := Over.mono_of_mono_left _
  exact R.rep.rationalMatrix_injective

theorem mem_dual (x : rationalPoints (complexDual (baseDatum hH a₀))) :
    R.rep.rationalMatrix x ∈ L.dual := by
  rw [← R.range_eq]
  exact ⟨x, rfl⟩

/-- Realize the intrinsic dual torus maps in the given matrices. -/
def embed (a : Choice F H) : TorusDualPoints a →* ComplexGL L.n :=
  R.rep.rationalMatrix.comp (pointEmbed hH a₀ a)

variable (a : Choice F H)

theorem embed_centralizer :
    L.dual ⊓ Subgroup.centralizer ((R.embed a).range : Set (ComplexGL L.n)) =
      (R.embed a).range := by
  rw [← R.range_eq]
  apply le_antisymm
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hc : x ∈ Subgroup.centralizer ((pointEmbed hH a₀ a).range : Set _) := by
      rintro _ ⟨z, rfl⟩
      apply R.injective
      rw [map_mul, map_mul]
      exact hx (R.embed a z) ⟨z, rfl⟩
    rw [pointEmbed_centralizer] at hc
    obtain ⟨z, rfl⟩ := hc
    exact ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨⟨pointEmbed hH a₀ a z, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg (R.embed a) (mul_comm w z)

theorem embed_coroots :
    Set.range (pin hH a).rootDatum.coroot = {x | IsDualRoot a L (R.embed a) x} := by
  rw [pointEmbed_coroots hH a₀]
  ext x
  exact (isDualRoot_iff a (pointEmbed hH a₀ a) L R.rep R.closed R.range_eq x).symm

theorem embed_galois (σ : Γ) :
    ∃ g : ComplexGL L.n, (g, σ) ∈ L.group ∧ ∀ z,
      g * R.embed a z * g⁻¹ = R.embed a (z.comp
        (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  obtain ⟨g, hg, hi⟩ := R.action σ
  obtain ⟨x, hx⟩ := pointEmbed_galois hH a₀ a σ
  refine ⟨R.rep.rationalMatrix x * g, ?_, fun z => ?_⟩
  · have hm : (R.rep.rationalMatrix x, (1 : Γ)) ∈ L.group := R.mem_dual x
    simpa using L.group.mul_mem hm hg
  · have he : R.rep.rationalMatrix (pointAction hH a₀ σ (pointEmbed hH a₀ a z)) =
        g * R.embed a z * g⁻¹ := hi _
    rw [conj_mul_conj, ← he, ← map_mul, ← map_inv R.rep.rationalMatrix, ← map_mul, hx]
    rfl

/-- The dual embedding properties need only individual lifts of the pinned action. -/
theorem isDual : IsDualEmbedding a L (R.embed a) := by
  refine ⟨R.injective.comp (pointEmbed_injective hH a₀ a), ?_,
    pointEmbed_diagonal hH a₀ a R.rep, R.embed_centralizer a,
    ⟨(pin hH a).isConnectedReductive, (pin hH a).rootIndex, (pin hH a).finiteRootIndex,
      (pin hH a).rootDatum, (pin hH a).isRootDatum, (pin hH a).isReduced,
      R.embed_coroots a⟩, R.embed_galois a⟩
  rintro _ ⟨z, rfl⟩
  exact R.mem_dual (pointEmbed hH a₀ a z)

theorem compare (b : Choice F H)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (∃ g, a.IsConjugationComparison K b g e) ↔
      ∃ x ∈ L.dual, ∀ z, x * R.embed b z * x⁻¹ = R.embed a (dualPullback a b e.hom z) := by
  rw [pointEmbed_compare hH a₀, ← R.range_eq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_, ⟨x, rfl⟩, fun z => ?_⟩
    have h := congrArg R.rep.rationalMatrix (hx z)
    rw [map_mul, map_mul, map_inv] at h
    exact h
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    refine ⟨x, fun z => R.injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hx z

/-- Package the embeddings when the matrix extension also satisfies the model hypotheses. -/
def dualModel (hc : IsClosed (L.group : Set (ComplexGL L.n × Γ)))
    (hs : ∃ s : Γ →* ComplexGL L.n, Continuous s ∧ ∀ σ, (s σ, σ) ∈ L.group)
    (ha : L.Algebraic)
    (hu : ∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    DualModel F H L where
  closed := hc
  section_exists := hs
  algebraic := ha
  reductive := hu
  embed := R.embed
  isDual := R.isDual
  compare := R.compare

end Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedRepresentation
