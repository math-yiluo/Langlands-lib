import Langlands.BaseChange.Unitary.SimilitudePointChart
import Langlands.BaseChange.Unitary.SimilitudeFixedSubgroupHaar

/-! # Local submersion for twisted conjugation of the fixed group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.GroupScheme Langlands.Global.LocalModularCharacter
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

/-- Local surjectivity for the action twisted by an endomorphism. -/
def SimilitudeFixedOpen {Y : Type} [Group Y] [TopologicalSpace Y] (ψ : Y →* Y) : Prop :=
  ∀ U ∈ 𝓝 (1 : Y), ∀ V ∈ 𝓝 (1 : Y),
    {z | ∃ a ∈ U, ∃ b ∈ V, ψ b = b ∧ a⁻¹ * b * ψ a = z} ∈ 𝓝 (1 : Y)

private theorem fixed_decomposition {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T : W →ₗ[K] W)
    (h : ∀ x, T (-x + T x) = -x + T x → T x = x) (y : W) :
    ∃ b c, T b = b ∧ -c + b + T c = y := by
  let D := T - LinearMap.id
  let R : D.range →ₗ[K] D.range := D.rangeRestrict.comp D.range.subtype
  have hi : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, x, rfl⟩ hx
    have he : T (T x - x) - (T x - x) = 0 := congrArg Subtype.val hx
    have ht := h x (by rw [add_comm, ← sub_eq_add_neg]; exact sub_eq_zero.mp he)
    apply Subtype.ext
    exact sub_eq_zero.mpr ht
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := LinearMap.injective_iff_surjective.mp hi (D.rangeRestrict y)
  have he : T (T c - c) - (T c - c) = T y - y := congrArg Subtype.val hc
  refine ⟨y - (T c - c), c, ?_, by abel⟩
  rw [map_sub, sub_eq_iff_eq_add.mp he]
  abel

variable {K : Type} [NontriviallyNormedField K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [IsAffine H.X.left]

local notation "P" => CommAlgCat.of K K
local notation "Q" => CommAlgCat.of K (DualNumber K)
local notation "X" => G.affinePoints P
local notation "E" d:max => (Fin d → K)
local notation "reg" T:max => strictDiffSubalgebra K K (0 : T)

local instance fixedCoeffTopology : TopologicalSpace P := inferInstanceAs (TopologicalSpace K)
local instance fixedCoeffRing : IsTopologicalRing P := inferInstanceAs (IsTopologicalRing K)
local instance fixedPointsTopology (G : GroupScheme (Spec (CommRingCat.of K))) :
    TopologicalSpace (G.affinePoints P) := G.affinePointsTopologicalSpace P
local instance fixedPointsGroup : IsTopologicalGroup X := G.affinePointsIsTopologicalGroup P

omit [IsAffine G.X.left] [IsAffine H.X.left] in
private theorem target_natural (j : G ⟶ H) {A B : Type} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (u : A →ₐ[K] B) (x : Lie.AffinePoints G A) :
    Lie.affineMap H u (G.affinePointsTarget j (CommAlgCat.of K A) x) =
      G.affinePointsTarget j (CommAlgCat.of K B) (Lie.affineMap G u x) :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality j (CommAlgCat.ofHom u)) x

set_option maxHeartbeats 800000 in
private theorem post_family (j : G ⟶ H) {T : Type} [NormedAddCommGroup T] [NormedSpace K T]
    {f : T → X} (hf : IsRegularFamily G (reg T) f) :
    ∃ h : IsRegularFamily H (reg T) (fun t => G.affinePointsTarget j P (f t)),
      ∀ v, familyTangent H 0 v _ h = G.affinePointsTarget j Q (familyTangent G 0 v f hf) := by
  let S := reg T
  let p := G.affinePointsTarget j (CommAlgCat.of K S) (liftFamily G S f hf)
  have hp (t : T) : Lie.affineMap H (familyEval S t) p = G.affinePointsTarget j P (f t) := by
    unfold p
    rw [target_natural, affineMap_familyEval_liftFamily]
  refine ⟨isRegularFamily_of_specialization H S p _ hp, fun v => ?_⟩
  rw [familyTangent, liftFamily_eq H S _ _ p hp]
  exact target_natural j (jet K (K := K) 0 v) (liftFamily G S f hf)

private theorem inv_tangent {T : Type} [NormedAddCommGroup T] [NormedSpace K T]
    {f : T → X} (hf : IsRegularFamily G (reg T) f) (v : T) :
    familyTangent G 0 v _ hf.inv = (familyTangent G 0 v f hf)⁻¹ := by
  have he : liftFamily G (reg T) _ hf.inv = (liftFamily G (reg T) f hf)⁻¹ :=
    liftFamily_eq G _ _ _ _ fun t => by rw [map_inv, affineMap_familyEval_liftFamily]
  rw [familyTangent, he, map_inv]
  rfl

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
attribute [local instance] chartLieKernelCommGroup chartLieKernelModule

omit [IsAffine G.X.left] in
private theorem decompose_tangent (f : G ≅ G)
    (h : ∀ x : lieKernel G K, let ψ := G.affinePointsTarget f.hom Q
      ψ (x.val⁻¹ * ψ x.val) = x.val⁻¹ * ψ x.val → ψ x.val = x.val)
    (y : lieKernel G K) : ∃ b c : lieKernel G K,
      G.affinePointsTarget f.hom Q b.val = b.val ∧
      c.val⁻¹ * b.val * G.affinePointsTarget f.hom Q c.val = y.val := by
  let T := (Lie.targetEquiv f K).toLinearMap
  have ht (x : Additive (lieKernel G K)) (hx : T (-x + T x) = -x + T x) : T x = x :=
    Additive.toMul.injective (Subtype.ext (h x.toMul (congrArg (fun z => z.toMul.val) hx)))
  obtain ⟨b, c, hb, hc⟩ := fixed_decomposition T ht (Additive.ofMul y)
  exact ⟨b.toMul, c.toMul, congrArg (fun z => z.toMul.val) hb, congrArg (fun z => z.toMul.val) hc⟩

variable [CompleteSpace K] [CharZero K]

set_option maxHeartbeats 1200000 in
/-- When the tangent automorphism has no nontrivial generalized fixed vectors,
twisted conjugation of its fixed subgroup fills a neighbourhood of one. -/
theorem similitudeFixedOpen_of_tangent (f : G ≅ G)
    (h : ∀ x : lieKernel G K, let ψ := G.affinePointsTarget f.hom Q
      ψ (x.val⁻¹ * ψ x.val) = x.val⁻¹ * ψ x.val → ψ x.val = x.val) :
    SimilitudeFixedOpen (G.affinePointsTarget f.hom P) := by
  obtain ⟨C, i, hi, hic⟩ := endomorphismFixedSubgroup_isClosedRepresentable f.hom
  have : IsClosedImmersion i.hom.hom.left := hic
  have : IsAffineHom C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : LocallyOfFiniteType C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : Mono i.hom.hom := hi.1
  obtain ⟨A⟩ := nonempty_similitudePointChart G (affineCartierSmooth K G inferInstance inferInstance)
  obtain ⟨B⟩ := nonempty_similitudePointChart C (affineCartierSmooth K C inferInstance inferInstance)
  let T := (E A.d) × (E B.d)
  let a (z : T) := A.φ.symm z.1
  let b (z : T) := B.φ.symm z.2
  let ψ := G.affinePointsTarget f.hom P
  let j := C.affinePointsTarget i P
  let F (z : T) := (a z)⁻¹ * j (b z) * ψ (a z)
  have ha : IsRegularFamily G (reg T) a :=
    A.reg.comp_hasStrictFDerivAt G hasStrictFDerivAt_fst Prod.fst_zero
  have hb : IsRegularFamily C (reg T) b :=
    B.reg.comp_hasStrictFDerivAt C hasStrictFDerivAt_snd Prod.snd_zero
  obtain ⟨hψ, hψ'⟩ := post_family f.hom ha
  obtain ⟨hj, hj'⟩ := post_family i hb
  have hF : IsRegularFamily G (reg T) F := (ha.inv.mul hj).mul hψ
  have ha₀ : a 0 = 1 := A.symm_zero
  have hb₀ : b 0 = 1 := B.symm_zero
  have h₀ : F 0 = 1 := by simp [F, ha₀, hb₀]
  have ha' : ContinuousAt a 0 := A.cont.comp_of_eq continuousAt_fst Prod.fst_zero
  have hb' : ContinuousAt b 0 := B.cont.comp_of_eq continuousAt_snd Prod.snd_zero
  have hjc : ContinuousAt (fun z => j (b z)) 0 := (C.continuous_affinePointsTarget P i).continuousAt.comp hb'
  have hc : ContinuousAt F 0 := (ha'.inv.mul hjc).mul
    ((G.continuous_affinePointsTarget P f.hom).continuousAt.comp ha')
  have hm : map F (𝓝 0) = 𝓝 1 := by
    apply A.map_nhds hF h₀ hc
    intro x
    obtain ⟨u, v, hu, hv⟩ := decompose_tangent f h x
    obtain ⟨y, hy⟩ := (affinePoints_fixed_iff hi _).mp hu
    have hmem : y ∈ lieKernel C K := (Lie.mem_lieKernel_comp_hom_iff i y).mp (by
      change C.affinePointsTarget i Q y ∈ lieKernel G K
      rw [hy]
      exact u.property)
    let z : T := (A.κ v, B.κ ⟨y, hmem⟩)
    have haz := familyTangent_comp G A.reg (σ := Prod.fst) hasStrictFDerivAt_fst Prod.fst_zero z
    have hbz := familyTangent_comp C B.reg (σ := Prod.snd) hasStrictFDerivAt_snd Prod.snd_zero z
    change familyTangent G 0 z a ha = familyTangent G 0 (A.κ v) A.φ.symm A.reg at haz
    change familyTangent C 0 z b hb = familyTangent C 0 (B.κ ⟨y, hmem⟩) B.φ.symm B.reg at hbz
    rw [A.realizes] at haz
    rw [B.realizes] at hbz
    change familyTangent C 0 z b hb = y at hbz
    refine ⟨z, ?_⟩
    exact (familyTangent_mul G 0 z (ha.inv.mul hj) hψ).trans (by
      rw [familyTangent_mul G 0 z ha.inv hj, inv_tangent ha z, hj', hψ', haz, hbz, hy]
      exact hv)
  intro U hU V hV
  rw [← hm]
  apply mem_map.mpr
  filter_upwards [ha'.preimage_mem_nhds (show U ∈ 𝓝 (a 0) by rwa [ha₀]),
    hjc.preimage_mem_nhds (show V ∈ 𝓝 (j (b 0)) by rwa [hb₀, map_one])] with z hz hz'
  exact ⟨a z, hz, j (b z), hz', (affinePoints_fixed_iff hi _).mpr ⟨b z, rfl⟩, rfl⟩

end Langlands.BaseChange.Unitary
