import Langlands.Geometry.Building.RootDatumValuation
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! # Transport of root valuations under Weil restriction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- Division of finite depths by a positive scale, fixing `⊤`. -/
def rootDepthDiv (d : ℝ) (hd : 0 < d) : WithTop ℝ ≃o WithTop ℝ :=
  (OrderIso.divRight₀ d hd).withTopCongr

@[simp] theorem rootDepthDiv_top (d : ℝ) (hd : 0 < d) : rootDepthDiv d hd ⊤ = ⊤ := rfl

@[simp] theorem rootDepthDiv_coe (d : ℝ) (hd : 0 < d) (r : ℝ) :
    rootDepthDiv d hd (r : WithTop ℝ) = ((r / d : ℝ) : WithTop ℝ) := rfl

@[simp] theorem rootDepthDiv_zero (d : ℝ) (hd : 0 < d) : rootDepthDiv d hd 0 = 0 := by
  rw [← WithTop.coe_zero, rootDepthDiv_coe, zero_div]

theorem rootDepthDiv_add (d : ℝ) (hd : 0 < d) (x y : WithTop ℝ) :
    rootDepthDiv d hd (x + y) = rootDepthDiv d hd x + rootDepthDiv d hd y := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe y => simp only [← WithTop.coe_add, rootDepthDiv_coe, add_div]

theorem rootDepthDiv_mul (d : ℝ) (hd : 0 < d) (r : ℝ) :
    rootDepthDiv d hd ((d * r : ℝ) : WithTop ℝ) = (r : WithTop ℝ) := by
  rw [rootDepthDiv_coe, mul_comm d r, mul_div_cancel_right₀ _ hd.ne']

variable {k l : Type u} [Field k] [Field l]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of l))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]

/-- Correspondences of the data used by the root-valuation axioms on two actual groups. -/
structure RootValuationTransport (i : S.toGrp ⟶ H) (j : T.toGrp ⟶ G)
    [Mono i.hom.hom.left] [Mono j.hom.hom.left] where
  /-- The comparison of rational points. -/
  points : rationalPoints H ≃* rationalPoints G
  /-- The comparison of characters. -/
  chars : characterLattice S ≃+ characterLattice T
  /-- The unscaled comparison of real cocharacters. -/
  cochars : V S ≃ₗ[ℝ] V T
  /-- The rational normalizer comparison. -/
  normalizer : normalizerPoints i ≃* normalizerPoints j
  /-- The normalizer comparison is the restriction of the point comparison. -/
  normalizer_val : ∀ n : normalizerPoints i, (normalizer n).val = points n.val
  /-- The character comparison carries relative roots onto relative roots. -/
  root_iff : ∀ a, chars a ∈ relativeRoots j ↔ a ∈ relativeRoots i
  /-- The point comparison carries each rational root group onto its counterpart. -/
  rootGroup_iff : ∀ a g, points g ∈ rootGroupPoints j (chars a) ↔ g ∈ rootGroupPoints i a
  /-- The two lattice comparisons are dual under character evaluation. -/
  eval_eq : ∀ a v, eval T (chars a) (cochars v) = eval S a v
  /-- The character comparison intertwines the Weyl actions. -/
  weyl_eq : ∀ n a, chars (weylAction i n a) = weylAction j (normalizer n) (chars a)
  /-- The cocharacter comparison intertwines the normalizer actions. -/
  cochars_action : ∀ n (v : V S), cochars (n • v) = normalizer n • cochars v

namespace RootValuationTransport

variable (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)

local notation "θ" => E.points
local notation "β" => E.chars
local notation "η" => E.normalizer
local notation "γ" => E.cochars
local notation "δ" => rootDepthDiv d hd

/-- The point comparison also reflects normalizer membership. -/
theorem normalizer_iff (g : rationalPoints H) : θ g ∈ normalizerPoints j ↔ g ∈ normalizerPoints i := by
  constructor
  · intro hg
    obtain ⟨n, hn⟩ := E.normalizer.surjective ⟨θ g, hg⟩
    have he : θ n.val = θ g := (E.normalizer_val n).symm.trans (congrArg Subtype.val hn)
    exact (θ).injective he ▸ n.property
  · intro hg
    let n : normalizerPoints i := ⟨g, hg⟩
    exact (E.normalizer_val n) ▸ (η n).property

open RootFunctionFamily

/-- The downstairs family evaluated on the corresponding characters and group points,
with depths divided by the positive scale. -/
def pullback (ψ : RootFunctionFamily T G) : RootFunctionFamily S H :=
  ⟨fun a g => δ (ψ (β a) (θ g))⟩

@[simp] theorem pullback_apply (ψ : RootFunctionFamily T G)
    (a : characterLattice S) (g : rationalPoints H) :
    pullback E d hd ψ a g = δ (ψ (β a) (θ g)) := rfl

/-- The group and character bijections and the depth order isomorphism determine
an upstairs family uniquely from its pullback. -/
theorem pullback_injective : Function.Injective (pullback E d hd) := by
  intro ψ χ h
  ext a g
  obtain ⟨a, rfl⟩ := E.chars.surjective a
  obtain ⟨g, rfl⟩ := (θ).surjective g
  exact (δ).injective (congrArg (fun φ : RootFunctionFamily S H =>
    φ a g) h)

/-- A downstairs translation by `v` corresponds to translation by `d • γ v`. -/
theorem pullback_vadd (ψ : RootFunctionFamily T G) (v : V S) :
    pullback E d hd ((d • γ v) +ᵥ ψ) = v +ᵥ pullback E d hd ψ := by
  ext a g
  rw [pullback_apply, vadd_apply, rootDepthDiv_add, vadd_apply, pullback_apply,
    map_smul, smul_eq_mul, E.eval_eq, rootDepthDiv_mul]

/-- Pullback commutes with the action of corresponding normalizer points. -/
theorem pullback_smul (ψ : RootFunctionFamily T G) (n : normalizerPoints i) :
    pullback E d hd ((η n) • ψ) = n • pullback E d hd ψ := by
  ext a g
  rw [pullback_apply, RootFunctionFamily.smul_apply, RootFunctionFamily.smul_apply, pullback_apply,
    E.weyl_eq, map_inv η]
  simp only [E.normalizer_val, map_mul, map_inv]

/-- Filtration membership at `r` is transported to membership at `d * r`. -/
theorem mem_rootFiltration_pullback_iff (ψ : RootFunctionFamily T G)
    (a : characterLattice S) (r : ℝ) (g : rationalPoints H) :
    θ g ∈ rootFiltration j ψ (β a) (d * r) ↔
      g ∈ rootFiltration i (pullback E d hd ψ) a r := by
  simp only [mem_rootFiltration, E.rootGroup_iff, pullback_apply]
  rw [← (δ).le_iff_le, rootDepthDiv_mul]

/-- The point equivalence transports the entire filtration set. -/
theorem image_rootFiltration_pullback (ψ : RootFunctionFamily T G)
    (a : characterLattice S) (r : ℝ) :
    θ '' rootFiltration i (pullback E d hd ψ) a r =
      rootFiltration j ψ (β a) (d * r) := by
  rw [← Set.image_preimage_eq (rootFiltration j ψ (β a) (d * r)) (θ).surjective]
  congr 1
  ext g
  exact (mem_rootFiltration_pullback_iff E d hd ψ a r g).symm

private theorem image_rootGroupPoints (a : characterLattice S) :
    θ '' (rootGroupPoints i a : Set (rationalPoints H)) = rootGroupPoints j (β a) := by
  rw [← Set.image_preimage_eq (rootGroupPoints j (β a) : Set (rationalPoints G)) (θ).surjective]
  congr 1
  ext g
  exact (E.rootGroup_iff a g).symm

private theorem not_opposite (a a' : characterLattice S)
    (h : ∀ t : ℝ, 0 < t → ((1 : ℝ) ⊗ₜ[ℤ] a' : Vstar S) ≠ -(t • (1 : ℝ) ⊗ₜ[ℤ] a)) :
    ∀ t : ℝ, 0 < t → ((1 : ℝ) ⊗ₜ[ℤ] β a' : Vstar T) ≠ -(t • (1 : ℝ) ⊗ₜ[ℤ] β a) := by
  intro t ht heq
  apply h t ht
  let f := (β).symm.toAddMonoidHom.toIntLinearMap
  have ha (x : characterLattice S) : f (β x) = x := (β).symm_apply_apply x
  simpa only [map_neg, map_smul, LinearMap.baseChange_tmul, ha] using
    congrArg (f.baseChange ℝ) heq

private theorem realizesReflection {a : characterLattice S} {n : normalizerPoints i}
    (hn : RealizesReflection i a n) :
    RealizesReflection j (β a) (η n) := by
  refine ⟨?_, ?_⟩
  · rw [← E.weyl_eq, hn.1, map_neg]
  · intro v hv
    obtain ⟨v, rfl⟩ := (γ).surjective v
    rw [E.eval_eq] at hv
    rw [← E.cochars_action, hn.2 v hv]

private theorem image_commutator_generators (ψ : RootFunctionFamily T G)
    (a a' : characterLattice S) (r s : ℝ) :
    (θ).toMonoidHom '' (⋃ (p : ℕ) (q : ℕ) (_ : 0 < p) (_ : 0 < q)
      (_ : p • a + q • a' ∈ relativeRoots i),
      rootFiltration i (pullback E d hd ψ) (p • a + q • a') (p * r + q * s)) =
    ⋃ (p : ℕ) (q : ℕ) (_ : 0 < p) (_ : 0 < q)
      (_ : p • β a + q • β a' ∈ relativeRoots j),
      rootFiltration j ψ (p • β a + q • β a') (p * (d * r) + q * (d * s)) := by
  have hr (p q : ℕ) : d * (p * r + q * s) = p * (d * r) + q * (d * s) := by ring
  have hc (p q : ℕ) : β (p • a + q • a') = p • β a + q • β a' := by
    rw [map_add, map_nsmul, map_nsmul]
  have hroot (p q : ℕ) : p • β a + q • β a' ∈ relativeRoots j ↔
      p • a + q • a' ∈ relativeRoots i := by
    rw [← hc]
    exact E.root_iff _
  have hf (p q : ℕ) : (θ).toMonoidHom '' rootFiltration i (pullback E d hd ψ)
        (p • a + q • a') (p * r + q * s) =
      rootFiltration j ψ (p • β a + q • β a') (p * (d * r) + q * (d * s)) := by
    change θ '' _ = _
    rw [image_rootFiltration_pullback, hc, hr]
  simp only [Set.image_iUnion, hf]
  ext g
  simp only [Set.mem_iUnion, hroot]

/-- The rescaled pullback of a valuation along the root datum correspondence satisfies
all root-valuation axioms on the original group. -/
theorem pullback_isRootDatumValuation {ψ : RootFunctionFamily T G}
    (hψ : IsRootDatumValuation j ψ) :
    IsRootDatumValuation i (pullback E d hd ψ) := by
  let hfilt := mem_rootFiltration_pullback_iff E d hd ψ
  refine
    { eq_top_of_not_mem_roots := ?_
      eq_top_of_not_mem := ?_
      three_le_encard := ?_
      one_mem := ?_
      mul_mem := ?_
      inv_mem := ?_
      eq_top_iff := ?_
      reflection := ?_
      commutator := ?_
      double := ?_
      opposite := ?_ }
  · intro a ha g
    rw [pullback_apply, hψ.eq_top_of_not_mem_roots _ (ha ∘ (E.root_iff a).mp), rootDepthDiv_top]
  · intro a ha g hg
    rw [pullback_apply, hψ.eq_top_of_not_mem _ ((E.root_iff a).mpr ha) _ (hg ∘ (E.rootGroup_iff a g).mp),
      rootDepthDiv_top]
  · intro a ha
    have himage : pullback E d hd ψ a '' (rootGroupPoints i a : Set (rationalPoints H)) =
        δ '' (ψ (β a) '' θ '' (rootGroupPoints i a : Set (rationalPoints H))) := by
      simp only [Set.image_image]
      rfl
    rw [himage, (δ).injective.encard_image, image_rootGroupPoints]
    exact hψ.three_le_encard _ ((E.root_iff a).mpr ha)
  · intro a ha r
    apply (hfilt a r 1).mp
    rw [map_one]
    exact hψ.one_mem _ ((E.root_iff a).mpr ha) _
  · intro a ha r g g' hg hg'
    apply (hfilt a r _).mp
    rw [map_mul]
    exact hψ.mul_mem _ ((E.root_iff a).mpr ha) _ _ _ ((hfilt a r g).mpr hg) ((hfilt a r g').mpr hg')
  · intro a ha r g hg
    apply (hfilt a r _).mp
    rw [map_inv]
    exact hψ.inv_mem _ ((E.root_iff a).mpr ha) _ _ ((hfilt a r g).mpr hg)
  · intro a ha g hg
    rw [pullback_apply, ← rootDepthDiv_top d hd, (δ).injective.eq_iff,
      hψ.eq_top_iff _ ((E.root_iff a).mpr ha) _ ((E.rootGroup_iff a g).mpr hg), ← map_one θ, (θ).injective.eq_iff]
  · intro a ha n hn
    obtain ⟨c, hc⟩ := hψ.reflection _ ((E.root_iff a).mpr ha) (η n)
      (realizesReflection E hn)
    refine ⟨c / d, fun g hg hg1 => ?_⟩
    have hg1' : θ g ≠ 1 := fun h => hg1 ((θ).injective (h.trans (map_one θ).symm))
    simpa only [pullback_apply, map_neg, map_mul, map_inv, E.normalizer_val,
      rootDepthDiv_add, rootDepthDiv_coe] using congrArg δ (hc _ ((E.rootGroup_iff a g).mpr hg) hg1')
  · intro a ha a' ha' h r s
    apply (Subgroup.map_le_map_iff_of_injective (f := (θ).toMonoidHom) (θ).injective).mp
    rw [Subgroup.map_commutator, MonoidHom.map_closure, MonoidHom.map_closure,
      MonoidHom.map_closure]
    change ⁅Subgroup.closure (θ '' rootFiltration i _ a r),
      Subgroup.closure (θ '' rootFiltration i _ a' s)⁆ ≤ Subgroup.closure _
    rw [image_rootFiltration_pullback, image_rootFiltration_pullback,
      image_commutator_generators E d hd]
    exact hψ.commutator _ ((E.root_iff a).mpr ha) _ ((E.root_iff a').mpr ha')
      (not_opposite E a a' h) _ _
  · intro a ha h2a g hg
    have h2a' : 2 • β a ∈ relativeRoots j := by
      simpa only [map_nsmul] using (E.root_iff (2 • a)).mpr h2a
    have hg' : θ g ∈ rootGroupPoints j (2 • β a) := by
      simpa only [map_nsmul] using (E.rootGroup_iff (2 • a) g).mpr hg
    simpa only [pullback_apply, two_nsmul, map_add, rootDepthDiv_add] using
      congrArg δ (hψ.double _ ((E.root_iff a).mpr ha) h2a' _ hg')
  · intro a ha g hg hg1 g' hg' g'' hg'' hn
    have hg1' : θ g ≠ 1 := fun h => hg1 ((θ).injective (h.trans (map_one θ).symm))
    have hneg (u : rationalPoints H) (hu : u ∈ rootGroupPoints i (-a)) :
        θ u ∈ rootGroupPoints j (-β a) := by
      simpa only [map_neg] using (E.rootGroup_iff (-a) u).mpr hu
    have hn' : θ g' * θ g * θ g'' ∈ normalizerPoints j := by
      rw [← map_mul, ← map_mul]
      exact (E.normalizer_iff _).mpr hn
    simpa only [pullback_apply, map_neg, rootDepthDiv_add, rootDepthDiv_zero] using
      congrArg δ (hψ.opposite _ ((E.root_iff a).mpr ha) _ ((E.rootGroup_iff a g).mpr hg) hg1'
        _ (hneg g' hg') _ (hneg g'' hg'') hn')

end RootValuationTransport

end Langlands.Geometry.Building
