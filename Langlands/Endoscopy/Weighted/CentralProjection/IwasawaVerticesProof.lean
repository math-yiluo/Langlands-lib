import Langlands.Endoscopy.Weighted.CentralProjection.IwasawaVertices
import Langlands.Endoscopy.Weighted.WeightTransportProof

/-! # Independence and transport of projected parabolic heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open _root_.AlgebraicGeometry CategoryTheory MeasureTheory QuotientIntegration Plancherel
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u v w i j k

namespace IwasawaFamily

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] :
    TopologicalSpace (GroupScheme.rationalPoints M) := rationalPointTopology F M.X

variable {G H I : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {M N : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [IsAffine N.X.left]
  (A : IwasawaFamily G M I)
  {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (π : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] V)

private lemma height_one {p : I} (a : A.par p) (ha : a.val ∈ A.K) :
    localHeight M (A.proj p a) = 1 := by
  let C := A.K.toSubgroup.comap (A.par p).subtype
  have hC : IsCompact (C : Set (A.par p)) :=
    (A.closed p).isClosedEmbedding_subtypeVal.isCompact_preimage A.compact
  have h := compactSubgroup_le_rationalCommonNormKernel M (C.map (A.proj p))
    (hC.image (A.continuous p))
  rw [← rationalNormLogarithm_ker] at h
  have he : rationalNormLogarithm M (A.proj p a) = 1 := h ⟨a, ha, rfl⟩
  simp [localHeight, he]

private lemma raw_of_mem (p : I) (g : G) (a : A.par p) (h : a.val⁻¹ * g ∈ A.K) :
    A.raw π g p = π (-(localHeight M (A.proj p a)).toAdd) := by
  let b := (A.factor p g).choose
  have hb : b.val⁻¹ * g ∈ A.K := (A.factor p g).choose_spec
  have hab : (b⁻¹ * a).val ∈ A.K := by
    change b.val⁻¹ * a.val ∈ A.K
    simpa [mul_inv_rev, mul_assoc] using A.K.mul_mem hb (A.K.inv_mem h)
  have he := A.height_one _ hab
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at he
  change π (-(localHeight M (A.proj p b)).toAdd) = _
  rw [he]

private lemma raw_right (g : G) {k : G} (hk : k ∈ A.K) (p : I) :
    A.raw π (g * k) p = A.raw π g p := by
  apply A.raw_of_mem π p _ (A.factor p g).choose
  rw [← mul_assoc]
  exact A.K.mul_mem (A.factor p g).choose_spec hk

private lemma raw_left (m : GroupScheme.rationalPoints M) (g : G) (p : I) :
    A.raw π (A.incl m * g) p = π (-(localHeight M m).toAdd) + A.raw π g p := by
  let b := (A.factor p g).choose
  let c : A.par p := ⟨A.incl m, A.mem p m⟩
  have hc : (c * b).val⁻¹ * (A.incl m * g) ∈ A.K := by
    change (A.incl m * b.val)⁻¹ * (A.incl m * g) ∈ A.K
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (A.factor p g).choose_spec
  rw [A.raw_of_mem π _ _ _ hc, map_mul, show A.proj p c = m from A.retract p m,
    map_mul]
  change π (-((localHeight M m).toAdd + (localHeight M (A.proj p b)).toAdd)) = _
  rw [neg_add, map_add]
  rfl

private lemma vertices_mk (p₀ : I) (T : Subgroup G) (ht : T ≤ A.incl.range) (g : G) (p : I) :
    A.vertices π p₀ T (Quotient.mk _ g) p = A.raw π g p - A.raw π g p₀ := by
  let q : LeftQuotient T := Quotient.mk _ g
  have h : q.out * g⁻¹ ∈ T := QuotientGroup.rightRel_apply.mp (Quotient.exact q.out_eq.symm)
  obtain ⟨m, hm⟩ := ht h
  have hg : q.out = A.incl m * g := by rw [hm, inv_mul_cancel_right]
  change A.raw π q.out p - A.raw π q.out p₀ = _
  rw [hg, A.raw_left, A.raw_left, add_sub_add_left_eq_sub]

private lemma raw_map (B : IwasawaFamily H N I) (j : H →* G) (l : N ⟶ M)
    (hc : A.Compatible B j l)
    (π' : (GroupScheme.rationalCharacters N →+ ℝ) →ₗ[ℝ] W) (e : W ≃ₗ[ℝ] V)
    (he : ∀ h : GroupScheme.rationalCharacters N →+ ℝ,
      π (h.comp (GroupScheme.characterRestrict l)) = e (π' h)) (h : H) (p : I) :
    A.raw π (j h) p = e (B.raw π' h p) := by
  let b := (B.factor p h).choose
  have hk : (j b.val)⁻¹ * j h ∈ A.K := by
    rw [← map_inv, ← map_mul]
    exact hc.compact _ (B.factor p h).choose_spec
  rw [A.raw_of_mem π p _ ⟨j b.val, hc.par p b⟩ hk, hc.proj]
  have hh (n : GroupScheme.rationalPoints N) :
      -(localHeight M (GroupScheme.rationalPoints.map l n)).toAdd =
        (-(localHeight N n).toAdd).comp (GroupScheme.characterRestrict l) := by
    ext χ
    exact congrArg Neg.neg (localHeight_restrict l n χ).symm
  rw [hh, he]
  rfl

end IwasawaFamily

theorem iwasawaVertices : IwasawaVerticesStatement.{u,v,w,i,j,k} := by
  intro F _ _ _ _ G _ _ _ M _ I _ A p₀ V _ _ _ _ _ dm _ π T ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a k
    apply A.raw_of_mem
    rw [inv_mul_cancel_left]
    exact k.property
  · intro g
    have hv : A.vertices π p₀ T (Quotient.mk _ g) = fun p => -A.raw π g p₀ + A.raw π g p := by
      funext p
      rw [A.vertices_mk π p₀ T ht, sub_eq_neg_add]
    rw [hv]
    simpa using weightTransport dm dm (LinearEquiv.refl ℝ V) 1 one_pos
      (by rw [one_smul]; change dm = dm.map id; rw [Measure.map_id])
      1 one_pos (-A.raw π g p₀) (A.raw π g)
  · intro g k hk
    funext p
    rw [A.vertices_mk π p₀ T ht, A.vertices_mk π p₀ T ht,
      A.raw_right π g hk, A.raw_right π g hk]
  · intro H _ _ _ N _ B j l hc W _ _ π' e he S hs a ha h p
    obtain ⟨m, rfl⟩ := ha
    rw [A.vertices_mk π p₀ T ht, B.vertices_mk π' p₀ S hs,
      A.raw_left, A.raw_left, add_sub_add_left_eq_sub,
      A.raw_map π B j l hc π' e he, A.raw_map π B j l hc π' e he, map_sub]

end Langlands.Endoscopy.Weighted.CentralProjection
