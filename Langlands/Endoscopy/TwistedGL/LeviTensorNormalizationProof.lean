import Langlands.Endoscopy.TwistedGL.LeviTensorNormalizationStatement
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.RankinSelberg.TwoBlockJacquetData
import Langlands.Representation.TensorProduct.FunctionalSliceComparison

/-! # The Whittaker line and normalization of the twisted Levi identification -/

noncomputable section
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker
open RankinSelberg.TwoBlockJacquet

universe u v z

namespace LeviTensorNormalization

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {n : ℕ} (D : BlockShape n)

local notation "𝕋" => F.canonicalTopologicalData

section Functionals

variable (π : Blocks.{u,v} F.canonicalTopologicalData D)

/-- Test the Levi equation at parameter zero on pure tensors. -/
private theorem mem_iff (ℓ : Module.Dual ℂ (BlockTensor 𝕋 D π)) :
    letI := F.canonicalTopologicalData.topology
    ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor 𝕋 D π 0).representation ↔
    ∀ (g : ∀ i, upperUnipotent (D.size i) F.Carrier) (x : ∀ i, (π i : Type v)),
      ℓ (PiTensorProduct.tprod ℂ (fun i => (π i).representation (g i) (x i))) =
        (∏ i, (entrywiseCharacter ψ.complex (D.size i) (g i) : ℂ)) *
          ℓ (PiTensorProduct.tprod ℂ x) := by
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing 𝕋
  have hρ : (leviTensor 𝕋 D π 0).representation = blockTensorRepresentation 𝕋 D π := by
    change D.blockTensor (fun i => (twistedBlocks 𝕋 D π 0 i).representation) =
      D.blockTensor (fun i => (π i).representation)
    congr 1
    funext i
    change Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (D.size i) 0)
      (π i).representation = _
    rw [F.canonicalTopologicalData.determinantComplexPower_zero, Langlands.twist_one]
  rw [hρ]
  change ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
    (blockTensorRepresentation 𝕋 D π) ↔ _
  constructor
  · intro h g x
    let a : leviUpperUnipotent (F := F.Carrier) D :=
      ⟨fun i => (g i).val, fun i _ => (g i).property⟩
    have he := h a (PiTensorProduct.tprod ℂ x)
    rw [blockTensorRepresentation, BlockShape.blockTensor_tprod,
      leviWhittakerCharacter_apply, Units.coe_prod] at he
    exact he
  · intro h g x
    have he : ℓ.comp (blockTensorRepresentation 𝕋 D π g) =
        (leviWhittakerCharacter D ψ.complex g : ℂ) • ℓ := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro y
      rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
        LinearMap.comp_apply, blockTensorRepresentation, BlockShape.blockTensor_tprod,
        LinearMap.smul_apply, smul_eq_mul, leviWhittakerCharacter_apply, Units.coe_prod]
      exact h (fun i => leviUpperUnipotentCoordinate D i g) y
    exact LinearMap.congr_fun he x

/-- Restriction to one coordinate intertwines the corresponding upper unipotent action. -/
private theorem slice_mem :
    letI := F.canonicalTopologicalData.topology
    ∀ (ℓ : functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
        (leviTensor 𝕋 D π 0).representation) (y : ∀ i, (π i : Type v)) (i : Fin D.length),
      (ℓ.val.compMultilinearMap (PiTensorProduct.tprod ℂ)).toLinearMap y i ∈
        functionals (upperUnipotent (D.size i) F.Carrier)
          (entrywiseCharacter ψ.complex (D.size i)) (π i).representation := by
  let := F.canonicalTopologicalData.topology
  intro ℓ y i g x
  let a : ∀ j, upperUnipotent (D.size j) F.Carrier := Pi.mulSingle i g
  have ha : (fun j => (π j).representation (a j) (Function.update y i x j)) =
      Function.update y i ((π i).representation g x) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [a]
    · simp [a, hj]
  have hχ : (∏ j, (entrywiseCharacter ψ.complex (D.size j) (a j) : ℂ)) =
      (entrywiseCharacter ψ.complex (D.size i) g : ℂ) := by
    rw [Fintype.prod_eq_single i]
    · simp [a]
    · intro j hj
      simp [a, hj]
  have h := (mem_iff F ψ D π ℓ.val).mp ℓ.property a (Function.update y i x)
  rw [ha, hχ] at h
  exact h

end Functionals

section Line

variable (π : Blocks.{u,max u v} F.canonicalTopologicalData D)

/-- The product functional generates the entire algebraic Whittaker space. -/
private theorem levi_line (hb : HasWhittakerBlocks.{u,v} F ψ D π) :
    letI := F.canonicalTopologicalData.topology
    let 𝓛 := functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor 𝕋 D π 0).representation
    ∃ ω : 𝓛, ω ≠ 0 ∧ ∀ ℓ : 𝓛, ∃ a : ℂ, ℓ = a • ω := by
  let := F.canonicalTopologicalData.topology
  let 𝓛 := functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
    (leviTensor 𝕋 D π 0).representation
  choose Ω hΩ hline using fun i => (hb i).2
  have hx : ∀ i, ∃ x : π i, (Ω i).val x ≠ 0 := by
    intro i
    by_contra! h
    exact hΩ i (Subtype.ext (LinearMap.ext h))
  choose x hx using hx
  let P := tensorContraction fun i => (Ω i).val
  have hp : P ∈ 𝓛 := by
    apply (mem_iff F ψ D π P).mpr
    intro g y
    rw [show P = tensorContraction (fun i => (Ω i).val) from rfl,
      tensorContraction_tprod, tensorContraction_tprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (Ω i).property (g i) (y i)
  let ω : 𝓛 := ⟨P, hp⟩
  have hx' : P (PiTensorProduct.tprod ℂ x) ≠ 0 := by
    unfold P
    rw [tensorContraction_tprod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  refine ⟨ω, fun h => hx' (LinearMap.congr_fun (congrArg Subtype.val h) _), ?_⟩
  intro ℓ
  let L (f : 𝓛) := (show Module.Dual ℂ (BlockTensor 𝕋 D π) from f.val).compMultilinearMap
    (PiTensorProduct.tprod ℂ)
  have hs (f : 𝓛) (y : ∀ i, (π i : Type (max u v))) (i : Fin D.length) :
      ∃ a : ℂ, (L f).toLinearMap y i = a • (Ω i).val := by
    obtain ⟨a, ha⟩ := hline i ⟨_, slice_mem F ψ D π f y i⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  let a := L ℓ x / L ω x
  refine ⟨a, Subtype.ext ?_⟩
  change (show Module.Dual ℂ (BlockTensor 𝕋 D π) from ℓ.val) = a • P
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  refine multilinear_eq_mul_of_slot_comparisons (L ω) (L ℓ) ?_ a x hx'
    (div_mul_cancel₀ (L ℓ x) hx').symm y
  intro b i hne
  obtain ⟨d, hd⟩ := hs ω b i
  obtain ⟨e, he⟩ := hs ℓ b i
  have hd' : d ≠ 0 := fun h => hne (hd.trans (by rw [h, zero_smul]))
  exact ⟨e / d, by rw [he, hd, smul_smul, div_mul_cancel₀ _ hd']⟩

end Line

section Pullback

variable (π : Blocks.{u,v} F.canonicalTopologicalData D)

/-- The tensor of block intertwiners pulls back a Whittaker functional. -/
private theorem pull_map (π' : Blocks.{u,v} 𝕋 D) (e : BlockEquivalences 𝕋 D π' π)
    (ℓ : Module.Dual ℂ (BlockTensor 𝕋 D π)) :
    letI := F.canonicalTopologicalData.topology
    ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor 𝕋 D π 0).representation →
    ℓ.comp (PiTensorProduct.map (fun i => (e i).toLinearMap)) ∈
      functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
        (leviTensor 𝕋 D π' 0).representation := by
  let := F.canonicalTopologicalData.topology
  intro hℓ
  apply (mem_iff F ψ D π' _).mpr
  intro g x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
    PiTensorProduct.map_tprod]
  have he : (fun i => (e i).toLinearMap ((π' i).representation (g i) (x i))) =
      (fun i => (π i).representation (g i) ((e i).toLinearMap (x i))) :=
    funext fun i => LinearMap.congr_fun ((e i).isIntertwining' (g i)) (x i)
  rw [he]
  exact (mem_iff F ψ D π ℓ).mp hℓ g _

/-- Transport by equality changes neither the action nor the character. -/
private theorem pull_cast {C : BlockShape n} (ρ : Blocks.{u,v} 𝕋 C) (h : C = D)
    (hπ : HEq ρ π) (ℓ : Module.Dual ℂ (BlockTensor 𝕋 D π)) :
    letI := F.canonicalTopologicalData.topology
    ℓ ∈ functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor 𝕋 D π 0).representation →
    ℓ.comp (blockTensorCast 𝕋 h hπ).toLinearMap ∈
      functionals (leviUpperUnipotent C) (leviWhittakerCharacter C ψ.complex)
        (leviTensor 𝕋 C ρ 0).representation := by
  subst D
  have := eq_of_heq hπ
  subst π
  exact fun hℓ => hℓ

/-- Reindexing the blocks only reorders the factors of the character. -/
private theorem pull_reindex (w : Equiv.Perm (Fin D.length))
    (ℓ : Module.Dual ℂ (BlockTensor 𝕋 (permutedShape D w) (permutedBlocks w π))) :
    letI := F.canonicalTopologicalData.topology
    ℓ ∈ functionals (leviUpperUnipotent (permutedShape D w))
      (leviWhittakerCharacter (permutedShape D w) ψ.complex)
      (leviTensor 𝕋 (permutedShape D w) (permutedBlocks w π) 0).representation →
    ℓ.comp (tensorReindex (B := D) π w).toLinearMap ∈
      functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
        (leviTensor 𝕋 D π 0).representation := by
  let := F.canonicalTopologicalData.topology
  intro hℓ
  apply (mem_iff F ψ D π _).mpr
  intro g x
  have hp := Equiv.prod_comp w.symm
    (fun i => (entrywiseCharacter ψ.complex (D.size i) (g i) : ℂ))
  have hr (y : ∀ i, (π i : Type v)) :
      tensorReindex (B := D) π w (PiTensorProduct.tprod ℂ y) =
        PiTensorProduct.tprod ℂ (fun i => y (w.symm i)) :=
    PiTensorProduct.reindex_tprod w y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hr, hr, ← hp]
  exact (mem_iff F ψ (permutedShape D w) (permutedBlocks w π) ℓ).mp hℓ
    (fun i => g (w.symm i)) (fun i => x (w.symm i))

/-- Reverse the indices and act by the pinned twist on each upper unipotent group. -/
private theorem pull_theta {K : Type z} [Field K] [Algebra K F.Carrier]
    (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (hψ : ∀ x, ψ (c x) = ψ x)
    (ℓ : Module.Dual ℂ (BlockTensor 𝕋 D.reverse (thetaBlocks F c hc hcont D π))) :
    letI := F.canonicalTopologicalData.topology
    ℓ ∈ functionals (leviUpperUnipotent D.reverse) (leviWhittakerCharacter D.reverse ψ.complex)
      (leviTensor 𝕋 D.reverse (thetaBlocks F c hc hcont D π) 0).representation →
    ℓ.comp (thetaTensor F c hc hcont D π).toLinearMap ∈
      functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
        (leviTensor 𝕋 D π 0).representation := by
  let := F.canonicalTopologicalData.topology
  intro hℓ
  apply (mem_iff F ψ D π _).mpr
  intro g x
  let δ := thetaBlocks F c hc hcont D π
  let a : ∀ i, upperUnipotent (D.reverse.size i) F.Carrier :=
    fun i => upperTwist c hc _ (g i.rev)
  have hχ : ∀ x, ψ.complex (c x) = ψ.complex x :=
    fun x => congrArg (fun z : Circle => (z : ℂ)) (hψ x)
  have hp : (∏ i, (entrywiseCharacter ψ.complex (D.reverse.size i) (a i) : ℂ)) =
      ∏ i, (entrywiseCharacter ψ.complex (D.size i) (g i) : ℂ) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    exact congrArg Units.val (entrywiseCharacter_upperTwist c hc ψ.complex hχ (g i.rev))
  have ha : (fun i => (δ i).representation (a i) (x i.rev)) =
      (fun i : Fin D.reverse.length => (π i.rev).representation (g i.rev) (x i.rev)) := by
    funext i
    change (π i.rev).representation
      (glTwist c _ hc (glTwist c _ hc (g i.rev))) (x i.rev) = _
    rw [glTwist_glTwist]
  have hm := (mem_iff F ψ D.reverse δ ℓ).mp hℓ a (fun i => x i.rev)
  rw [hp, ha] at hm
  have hr (y : ∀ i, (π i : Type v)) :
      thetaTensor F c hc hcont D π (PiTensorProduct.tprod ℂ y) =
        PiTensorProduct.tprod ℂ (fun i : Fin D.reverse.length => y i.rev) :=
    PiTensorProduct.reindex_tprod Fin.revPerm y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hr, hr]
  exact hm

end Pullback

section Scalars

variable (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)

/-- A family of scalar multiples induces multiplication by the product. -/
private theorem tensor_smul (e e' : BlockEquivalences 𝕋 D π' π) (a : Fin D.length → ℂ)
    (he : ∀ i x, e i x = a i • e' i x) :
    PiTensorProduct.map (fun i => (e i).toLinearMap) =
      (∏ i, a i) • PiTensorProduct.map (fun i => (e' i).toLinearMap) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  have hy : (fun i => (e i).toLinearMap (y i)) =
      (fun i => a i • (e' i).toLinearMap (y i)) := funext fun i => he i (y i)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.smul_apply, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
    hy, MultilinearMap.map_smul_univ]

/-- Any nonzero scalar can be introduced in a single block. -/
private theorem rescale (r : Fin D.length) (e : BlockEquivalences 𝕋 D π' π)
    (a : ℂ) (ha : a ≠ 0) :
    ∃ e' : BlockEquivalences 𝕋 D π' π, PiTensorProduct.map (fun i => (e' i).toLinearMap) =
      a • PiTensorProduct.map (fun i => (e i).toLinearMap) := by
  let := F.canonicalTopologicalData.topology
  let d (i : Fin D.length) : ℂˣ := if i = r then Units.mk0 a ha else 1
  let e' : BlockEquivalences 𝕋 D π' π := fun i =>
    Representation.Equiv.mk ((e i).toLinearEquiv.trans (LinearEquiv.smulOfUnit (d i))) (by
      intro g
      apply LinearMap.ext
      intro x
      change (d i : ℂ) • e i ((π' i).representation g x) =
        (π i).representation g ((d i : ℂ) • e i x)
      rw [map_smul]
      exact congrArg ((d i : ℂ) • ·) (LinearMap.congr_fun ((e i).isIntertwining' g) x))
  have hd : (∏ i, (d i : ℂ)) = a := by
    rw [Fintype.prod_eq_single r]
    · simp [d]
    · intro i hi
      simp [d, hi]
  refine ⟨e', ?_⟩
  rw [tensor_smul F D π' π e' e (fun i => (d i : ℂ)) (fun _ _ => rfl), hd]

/-- Compare block identifications by endomorphisms of the target factors. -/
private theorem proportional (hb : HasWhittakerBlocks.{u,v} F ψ D π)
    (e e' : BlockEquivalences 𝕋 D π' π) :
    ∃ a : ℂ, PiTensorProduct.map (fun i => (e i).toLinearMap) =
      a • PiTensorProduct.map (fun i => (e' i).toLinearMap) := by
  let := F.canonicalTopologicalData.topology
  choose a ha using fun i =>
    (hb i).1 ((e i).toIntertwiningMap.comp (e' i).symm.toIntertwiningMap)
  refine ⟨_, tensor_smul F D π' π e e' a ?_⟩
  intro i x
  have h := ha i (e' i x)
  change e i ((e' i).symm (e' i x)) = a i • e' i x at h
  rwa [Representation.Equiv.symm_apply_apply] at h

end Scalars

/-- Normalize a family of proportional maps by the action of the composite on a line
in the dual. The initial composite is surjective and the family allows rescaling. -/
private theorem normalize {V W E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (J : V ≃ₗ[ℂ] W) (M : E → W →ₗ[ℂ] V)
    (L : Submodule ℂ (Module.Dual ℂ V)) (H : E → Prop)
    (hH : ∀ e, H e ↔ ∃ f : L, f ≠ 0 ∧ ∀ x, f.val (M e (J x)) = f.val x)
    (ω : L) (hω : ω ≠ 0) (hline : ∀ ℓ : L, ∃ a : ℂ, ℓ = a • ω)
    (e₀ : E) (hsurj : Function.Surjective (M e₀))
    (hpull : ω.val.comp ((M e₀).comp J.toLinearMap) ∈ L)
    (hscale : ∀ a : ℂ, a ≠ 0 → ∃ e, M e = a • M e₀)
    (hprop : ∀ e e', ∃ a : ℂ, M e = a • M e') :
    (∃ e, H e) ∧ ∀ e, H e → (∀ (ℓ : L) x, ℓ.val (M e (J x)) = ℓ.val x) ∧
      ∀ e', H e' → M e = M e' := by
  have hex : ∃ y, ω.val y ≠ 0 := by
    by_contra! h
    exact hω (Subtype.ext (LinearMap.ext h))
  obtain ⟨y, hy⟩ := hex
  constructor
  · obtain ⟨a, ha⟩ := hline ⟨_, hpull⟩
    have heval (x : V) : ω.val (M e₀ (J x)) = a * ω.val x :=
      LinearMap.congr_fun (congrArg Subtype.val ha) x
    have hne : a ≠ 0 := by
      obtain ⟨u, hu⟩ := hsurj y
      obtain ⟨x, hx⟩ := J.surjective u
      intro hz
      exact hy (by rw [← hu, ← hx, heval, hz, zero_mul])
    obtain ⟨e, he⟩ := hscale a⁻¹ (inv_ne_zero hne)
    refine ⟨e, (hH e).mpr ⟨ω, hω, fun x => ?_⟩⟩
    rw [he, LinearMap.smul_apply, map_smul, smul_eq_mul, heval, inv_mul_cancel_left₀ hne]
  · have hfix (e : E) (he : H e) (ℓ : L) (x : V) : ℓ.val (M e (J x)) = ℓ.val x := by
      obtain ⟨f, hf, hf'⟩ := (hH e).mp he
      obtain ⟨b, rfl⟩ := hline f
      obtain ⟨a, rfl⟩ := hline ℓ
      have hb : b ≠ 0 := fun h => hf (by rw [h, zero_smul])
      have h := hf' x
      change b * ω.val (M e (J x)) = b * ω.val x at h
      change a * ω.val (M e (J x)) = a * ω.val x
      rw [mul_left_cancel₀ hb h]
    intro e he
    refine ⟨hfix e he, ?_⟩
    intro e' he'
    obtain ⟨d, hd⟩ := hprop e e'
    have h := hfix e he ω y
    rw [hd, LinearMap.smul_apply, map_smul, smul_eq_mul, hfix e' he' ω y] at h
    have hd' : d = 1 := mul_right_cancel₀ hy (h.trans (one_mul _).symm)
    rwa [hd', one_smul] at hd

end LeviTensorNormalization

open LeviTensorNormalization

/-- A normalized identification exists. Its tensor map is unique and the composite
with pinned reversal and reindexing fixes the entire Levi Whittaker line. -/
theorem leviTensorNormalization : LeviTensorNormalizationStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ n hn hψ D π' π w h hπ
  let := F.canonicalTopologicalData.topology
  dsimp only
  intro hb he
  obtain ⟨e₀⟩ := he
  obtain ⟨ω, hω, hline⟩ := levi_line F ψ D π hb
  refine ⟨⟨ω, hω, hline⟩, ?_⟩
  let T := F.canonicalTopologicalData
  let δ := thetaBlocks F c hc hcont D π
  let J := ((thetaTensor F c hc hcont D π).trans (tensorReindex (B := D.reverse) δ w)).trans
    (blockTensorCast T h hπ)
  let M (e : BlockEquivalences T D π' π) := PiTensorProduct.map (fun i => (e i).toLinearMap)
  let L : Submodule ℂ (Module.Dual ℂ (BlockTensor T D π)) :=
    functionals (leviUpperUnipotent D) (leviWhittakerCharacter D ψ.complex)
      (leviTensor T D π 0).representation
  let H := IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w
  refine normalize J M L H ?_ ω hω hline e₀ ?_ ?_
    (rescale F D π' π (D.coordinateBlock ⟨0, hn⟩) e₀) (proportional F ψ D π' π hb)
  · intro e
    constructor
    · rintro ⟨_, _, f, hf, hfix⟩
      exact ⟨f, hf, hfix⟩
    · rintro ⟨f, hf, hfix⟩
      exact ⟨h, hπ, f, hf, hfix⟩
  · exact (PiTensorProduct.congr (fun i => (e₀ i).toLinearEquiv)).surjective
  · have h₁ := pull_map F ψ D π π' e₀ ω.val ω.property
    have h₂ := pull_cast F ψ D π' (permutedBlocks (B := D.reverse) w δ) h hπ _ h₁
    have h₃ := pull_reindex F ψ D.reverse δ w _ h₂
    exact pull_theta F ψ D π c hc hcont hψ _ h₃

end Langlands.Endoscopy.TwistedGL
