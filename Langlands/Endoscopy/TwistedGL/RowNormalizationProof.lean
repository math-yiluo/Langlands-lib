import Langlands.Endoscopy.TwistedGL.RowNormalizationStatement
import Langlands.Endoscopy.TwistedGL.MatchedRowsProof
import Langlands.Endoscopy.TwistedGL.RightRectangleRows
import Langlands.Endoscopy.TwistedGL.PinnedJacquetProof
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Simultaneous normalization on the factors and their row inductions -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis Whittaker
open GenericIntertwining.BlockModels FiniteTensor MeasureTheory

universe u v z

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace RowNormalization

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : Continuous c) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hψ : ∀ x, ψ (c x) = ψ x) {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

section Factors

private abbrev Rep (m : ℕ) := SmoothRep.{0,u,v} ℂ (GeneralLinear m F.Carrier)

private def Good {m : ℕ} (V : Rep.{u,v} F m) (ℓ : Module.Dual ℂ V) : Prop :=
  ℓ ≠ 0 ∧ ℓ ∈ functionals (upperUnipotent m F.Carrier) (entrywiseCharacter ψ.complex m)
    V.representation

private theorem good_exists (hn : 0 < n) (V : Rep.{u,v} F n)
    (hi : V.representation.IsIrreducible) (ht : (𝕋).IsTempered V.representation) :
    ∃ ℓ, Good F ψ V ℓ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨ℓ,hℓ⟩ := (RankinSelberg.analyticTemperedWhittakerType F ψ V.representation hi ht).exists_ne_zero
  refine ⟨ℓ.val, hℓ, ?_⟩
  rw [entrywiseCharacter_eq_standardCharacter]
  exact ℓ.property

private theorem good_comp {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G V} {τ : Representation ℂ G W}
    (U : Subgroup G) (χ : U →* ℂˣ) (e : π.Equiv τ) {ℓ : Module.Dual ℂ W}
    (h : ℓ ≠ 0 ∧ ℓ ∈ functionals U χ τ) :
    ℓ.comp e.toLinearMap ≠ 0 ∧ ℓ.comp e.toLinearMap ∈ functionals U χ π := by
  constructor
  · intro hz
    apply h.1
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
    exact LinearMap.congr_fun hz x
  · intro g x
    change ℓ (e (π g.val x)) = _
    rw [show e (π g.val x) = τ g.val (e x) from LinearMap.congr_fun (e.isIntertwining' g.val) x]
    exact h.2 g (e x)

/-- Fix the scalar on an individual tempered block. -/
private theorem scale (hn : 0 < n) (V' V : Rep.{u,v} F n)
    (hi : V.representation.IsIrreducible) (ht : (𝕋).IsTempered V.representation)
    {ℓ' : Module.Dual ℂ V'} {ℓ : Module.Dual ℂ V}
    (h' : Good F ψ V' ℓ') (h : Good F ψ V ℓ) (a : V'.representation.Equiv V.representation) :
    ∃ e : V'.representation.Equiv V.representation, ∀ x, ℓ (e x) = ℓ' x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht' := RankinSelberg.analyticTemperedWhittakerType F ψ V.representation hi ht
  have hh := good_comp _ _ a.symm h'
  have hℓ := h.2
  rw [entrywiseCharacter_eq_standardCharacter] at hh hℓ
  obtain ⟨b,hb⟩ := ht'.eq_smul (ℓ₀ := ⟨ℓ,hℓ⟩) h.1 ⟨_,hh.2⟩
  have he : ℓ'.comp a.symm.toLinearMap = b • ℓ := congrArg Subtype.val hb
  have hne : b ≠ 0 := fun hz => hh.1 (he.trans (by rw [hz, zero_smul]))
  let e : V'.representation.Equiv V.representation := Representation.Equiv.mk
    (a.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _ b hne)) (fun g => by
      apply LinearMap.ext
      intro x
      change b • a (V'.representation g x) = V.representation g (b • a x)
      rw [map_smul]
      exact congrArg (b • ·) (LinearMap.congr_fun (a.isIntertwining' g) x))
  refine ⟨e, fun x => ?_⟩
  have hx := LinearMap.congr_fun he (a x)
  change ℓ' (a.symm (a x)) = b • ℓ (a x) at hx
  change ℓ (b • a x) = _
  rw [map_smul, ← hx, Representation.Equiv.symm_apply_apply]

private abbrev Forms (D : BlockShape n) (π : Blocks.{u,v} 𝕋 D) :=
  ∀ i, Module.Dual ℂ (π i)

variable (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D) (L : Forms F D π)

include hψ in
private theorem good_theta (h : ∀ i, Good F ψ (π i) (L i)) (i : Fin D.reverse.length) :
    Good F ψ (thetaBlocks F c hc hcont D π i) (L i.rev) := by
  refine ⟨(h i.rev).1, fun g x => ?_⟩
  have hχ := entrywiseCharacter_upperTwist c hc ψ.complex
    (fun a => congrArg (fun w : Circle => (w : ℂ)) (hψ a)) g
  have he := (h i.rev).2 (upperTwist c hc _ g) x
  erw [hχ] at he
  exact he

private theorem product_good (h : ∀ i, Good F ψ (π i) (L i)) :
    productFunctional L ≠ 0 ∧ productFunctional L ∈ functionals (leviUpperUnipotent D)
      (leviWhittakerCharacter D ψ.complex) (leviTensor 𝕋 D π 0).representation := by
  constructor
  · have hex (i) : ∃ x, L i x ≠ 0 := by
      by_contra! hz
      exact (h i).1 (LinearMap.ext hz)
    choose x hx using hex
    intro hz
    have hn := LinearMap.congr_fun hz (PiTensorProduct.tprod ℂ x)
    rw [productFunctional_tprod, LinearMap.zero_apply] at hn
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hx i) hn
  · have hrep : (leviTensor 𝕋 D π 0).representation = D.blockTensor (fun i => (π i).representation) := by
      change D.blockTensor (fun i => (twistedBlocks 𝕋 D π 0 i).representation) = _
      congr 1
      funext i
      change Langlands.twist ((𝕋).determinantComplexPower (D.size i) 0) (π i).representation = _
      rw [(𝕋).determinantComplexPower_zero, Langlands.twist_one]
    intro g x
    rw [hrep]
    suffices he : (productFunctional L).comp (D.blockTensor (fun i => (π i).representation) g.val) =
        (leviWhittakerCharacter D ψ.complex g : ℂ) • productFunctional L from
      LinearMap.congr_fun he x
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    change productFunctional L (D.blockTensor (fun i => (π i).representation) g.val
      (PiTensorProduct.tprod ℂ y)) = (leviWhittakerCharacter D ψ.complex g : ℂ) *
        productFunctional L (PiTensorProduct.tprod ℂ y)
    rw [BlockShape.blockTensor_tprod, productFunctional_tprod, productFunctional_tprod,
      leviWhittakerCharacter_apply, Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (h i).2 (leviUpperUnipotentCoordinate D i g) (y i)

end Factors

section Products

private theorem product_reindex {k : ℕ} {V : Fin k → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (l : ∀ i, Module.Dual ℂ (V i))
    (w : Equiv.Perm (Fin k)) (x : PiTensorProduct ℂ V) :
    productFunctional (fun i => l (w.symm i)) (PiTensorProduct.reindex ℂ V w x) =
      productFunctional l x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod a y =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.reindex_tprod,
      productFunctional_tprod, productFunctional_tprod]
    exact congrArg (a • ·) (Equiv.prod_comp w.symm (fun i => l i (y i)))

private theorem product_cast {D E : BlockShape n} {π : Blocks.{u,v} 𝕋 D} {τ : Blocks.{u,v} 𝕋 E}
    {L : Forms F D π} {M : Forms F E τ} (h : D = E) (hπ : HEq π τ) (hL : HEq L M)
    (x : BlockTensor 𝕋 D π) :
    productFunctional M (blockTensorCast 𝕋 h hπ x) = productFunctional L x := by
  cases h
  cases hπ
  cases hL
  rfl

variable (D : BlockShape n) (π' π : Blocks.{u,max u v} F.canonicalTopologicalData D)
    (L' : Forms F D π') (L : Forms F D π) (w : Equiv.Perm (Fin D.length))

private def Aligned : Prop :=
  ∀ i, D.size (w⁻¹ i).rev = D.size i ∧
    HEq (thetaBlocks F c hc hcont D π (w⁻¹ i)) (π' i) ∧ HEq (L (w⁻¹ i).rev) (L' i)

private theorem forms_heq {D E : BlockShape n} {π : Blocks.{u,v} 𝕋 D} {τ : Blocks.{u,v} 𝕋 E}
    {L : Forms F D π} {M : Forms F E τ} (h : D = E) (hπ : HEq π τ)
    (hL : ∀ i, HEq (L i) (M (Fin.cast (congrArg BlockShape.length h) i))) : HEq L M := by
  cases h
  cases hπ
  exact heq_of_eq (funext fun i => eq_of_heq (hL i))

private theorem normalized (hL : ∀ i, Good F ψ (π i) (L i))
    (h : Aligned.{u,v,z} F c hc hcont D π' π L' L w)
    (e : BlockEquivalences 𝕋 D π' π) (he : ∀ i x, L i (e i x) = L' i x) :
    IsLeviNormalized.{u,v,z} F c hc hcont ψ D π' π w e := by
  let δ := thetaBlocks F c hc hcont D π
  let M : Forms F D.reverse δ := fun j => L j.rev
  let τ := permutedBlocks (B := D.reverse) (T := 𝕋) w δ
  let N : Forms F (permutedShape D.reverse w) τ := fun j => M (w⁻¹ j)
  have hD : permutedShape D.reverse w = D := BlockShape.ext_of_size rfl fun i => (h i).1
  have hπ : HEq τ π' := blocks_heq_of_cast 𝕋 hD τ π' fun i => (h i).2.1
  have hN : HEq N L' := forms_heq F hD hπ fun i => (h i).2.2
  have hp := product_good F ψ D π L hL
  refine ⟨hD,hπ,⟨_,hp.2⟩,fun h0 => hp.1 (congrArg Subtype.val h0),fun x => ?_⟩
  let y := thetaTensor F c hc hcont D π x
  let z := tensorReindex (B := D.reverse) (T := 𝕋) δ w y
  have he' : (fun i => (L i).comp (e i).toLinearMap) = L' :=
    funext fun i => LinearMap.ext (he i)
  refine (productFunctional_map L (fun i => (e i).toLinearMap) (blockTensorCast 𝕋 hD hπ z)).trans ?_
  rw [he', product_cast F hD hπ hN]
  exact (product_reindex M w y).trans (product_reindex L Fin.revPerm x)

private theorem aligned_reorder (h : Aligned.{u,v,z} F c hc hcont D π' π L' L w)
    (r : Equiv.Perm (Fin D.length)) :
    Aligned.{u,v,z} F c hc hcont (permutedShape D r⁻¹) (permutedBlocks r⁻¹ π')
      (permutedBlocks r⁻¹ π) (fun i => L' (r i)) (fun i => L (r i)) (r⁻¹ * w * thetaWeyl r) := by
  intro i
  have hi : r (((r⁻¹ * w * thetaWeyl r)⁻¹ i).rev) = (w⁻¹ (r i)).rev := by
    change r (r.symm (w.symm (r i)).rev).rev.rev = _
    rw [Fin.rev_rev, r.apply_symm_apply]
    rfl
  have aux (j : Fin D.length) (hj : j = (w⁻¹ (r i)).rev) :
      D.size j = D.size (r i) ∧
      HEq (SmoothRep.pullback (glTwistContinuous c (D.size j) hc hcont) (π j)) (π' (r i)) ∧
      HEq (L j) (L' (r i)) := by
    cases hj
    exact h (r i)
  exact aux _ hi

end Products

section Families

local instance : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
local instance : MeasurableSpace F.Carrier := borel F.Carrier
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance (m : ℕ) : MeasurableSpace (GeneralLinear m F.Carrier) := borel _
local instance (m : ℕ) : BorelSpace (GeneralLinear m F.Carrier) := ⟨rfl⟩

variable (D : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData D)
    (L : Forms F D π)

private abbrev Tempered : Prop := ∀ i, (π i).representation.IsIrreducible ∧
  (𝕋).IsTempered (π i).representation

/-- Use one choice function for all block data, including equal data in different indexings. -/
private def family : ∀ s, functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
    ((standard F D).ind (leviAction F D π s)) :=
  Classical.epsilon (JacquetFamily F D π ψ Measure.addHaar (productFunctional L))

private theorem family_spec (hj : JacquetExistence.{u,v}) (ht : Tempered F D π)
    (h : ∀ i, Good F ψ (π i) (L i)) :
    JacquetFamily F D π ψ Measure.addHaar (productFunctional L) (family F ψ D π L) := by
  have hp := product_good F ψ D π L h
  exact Classical.epsilon_spec (hj F D π ψ Measure.addHaar _ ht hp.1 hp.2)

private def value (s : Fin D.length → ℂ) : Module.Dual ℂ (induced 𝕋 D π s) :=
  (family F ψ D π L s).val.comp (source F D π s).toLinearMap

private def realValue (t : Fin D.length → ℝ) : Module.Dual ℂ ((𝕋).twistedProductInduced D π t) :=
  (value F ψ D π L (fun j => (t j : ℂ))).comp (yEquiv 𝕋 D π t).toLinearMap

private theorem realValue_good (hj : JacquetExistence.{u,v}) (ht : Tempered F D π)
    (h : ∀ i, Good F ψ (π i) (L i)) (t : Fin D.length → ℝ) :
    Good F ψ ((𝕋).twistedProductInduced D π t) (realValue F ψ D π L t) := by
  let s := fun i => (t i : ℂ)
  have hn := (family_spec F ψ D π L hj ht h).nonzero s
  exact good_comp _ _ (yEquiv 𝕋 D π t) (good_comp _ _ (source F D π s)
    ⟨hn, (family F ψ D π L s).property⟩)

private theorem tempered_theta (ht : Tempered F D π) :
    Tempered F D.reverse (thetaBlocks F c hc hcont D π) := by
  intro i
  let θ := glTwistContinuous c (D.size i.rev) hc hcont
  exact ⟨(isIrreducible_comp_continuousMulEquiv_iff _ θ).mpr (ht i.rev).1,
    (𝕋).isTempered_comp_continuousMulEquiv _ θ (ht i.rev).2⟩

variable (hj : JacquetExistence.{u,v}) (hp : PinnedJacquetStatement.{u,v,z})
    (ht : Tempered F D π) (h : ∀ i, Good F ψ (π i) (L i))

local notation "δθ" => thetaBlocks F c hc hcont D π
local notation "Lθ" => (fun i : Fin D.reverse.length => L (Fin.rev i))

include hψ hj hp ht h in
private theorem value_pinned_map (π' : Blocks.{u,v} 𝕋 D) (L' : Forms F D π')
    (ht' : Tempered F D π') (h' : ∀ i, Good F ψ (π' i) (L' i))
    (e : BlockEquivalences 𝕋 D π' π) (he : ∀ i x, L i (e i x) = L' i x)
    (s : Fin D.length → ℂ) (P : PinnedPullback F c hc hcont D π s) (f : induced 𝕋 D π' s) :
    value F ψ D.reverse δθ Lθ (thetaParameter s) (P.equiv.toLinearEquiv
      (induceBlocks 𝕋 D π' π e s f)) = value F ψ D π' L' s f := by
  have hθ := family_spec F ψ D.reverse δθ Lθ hj (tempered_theta F c hc hcont D π ht)
    (good_theta F c hc hcont ψ hψ D π L h)
  refine hp F c hc hcont D ψ Measure.addHaar π' π e hψ (productFunctional L')
    (productFunctional Lθ) ?_ _ _ (family_spec F ψ D π' L' hj ht' h') hθ s P f
  intro x
  refine (product_reindex L Fin.revPerm _).trans ?_
  have he' : (fun i => (L i).comp (e i).toLinearMap) = L' :=
    funext fun i => LinearMap.ext (he i)
  rw [productFunctional_map, he']

include hψ hj hp ht h in
private theorem value_pinned (s : Fin D.length → ℂ) (P : PinnedPullback F c hc hcont D π s)
    (f : induced 𝕋 D π s) :
    value F ψ D.reverse δθ Lθ (thetaParameter s) (P.equiv.toLinearEquiv f) = value F ψ D π L s f := by
  let a : BlockEquivalences 𝕋 D π π := fun i => Representation.Equiv.refl _
  have hid : induceBlocks 𝕋 D π π a s f = f := by
    apply induced_ext
    intro g
    unfold induceBlocks
    rw [inducedEval_inducedBlockMap]
    change PiTensorProduct.map (fun _ => LinearMap.id) (inducedEval f g) = _
    rw [PiTensorProduct.map_id]
    rfl
  have he := value_pinned_map F c hc hcont ψ hψ D π L hj hp ht h π L ht h a
    (fun _ _ => rfl) s P f
  rw [hid] at he
  exact he

include hc hcont hψ hj hp ht h in
private theorem realValue_map (π' : Blocks.{u,v} 𝕋 D) (L' : Forms F D π')
    (ht' : Tempered F D π') (h' : ∀ i, Good F ψ (π' i) (L' i))
    (e : BlockEquivalences 𝕋 D π' π) (he : ∀ i x, L i (e i x) = L' i x)
    (t : Fin D.length → ℝ) (x : (𝕋).twistedProductInduced D π' t) :
    realValue F ψ D π L t (productEquiv 𝕋 (D := D) (ρ' := π') (ρ := π) t e x) =
      realValue F ψ D π' L' t x := by
  let s := fun j => (t j : ℂ)
  let f := yEquiv 𝕋 D π' t x
  let g := induceBlocks 𝕋 D π' π e s f
  obtain ⟨P⟩ := (pinnedPullback F c hc hcont D π s).1
  change value F ψ D π L s (yEquiv 𝕋 D π t ((yEquiv 𝕋 D π t).symm g)) = value F ψ D π' L' s f
  rw [Representation.Equiv.apply_symm_apply]
  exact (value_pinned F c hc hcont ψ hψ D π L hj hp ht h s P g).symm.trans
    (value_pinned_map F c hc hcont ψ hψ D π L hj hp ht h π' L' ht' h' e he s P f)

private theorem value_congr {s t : Fin D.length → ℂ} (hst : s = t)
    (f : induced 𝕋 D π s) (g : induced 𝕋 D π t)
    (he : ∀ a, inducedEval f a = inducedEval g a) :
    value F ψ D π L s f = value F ψ D π L t g := by
  cases hst
  exact congrArg (value F ψ D π L s) (induced_ext 𝕋 he)

end Families

section Matching

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (t : ∀ i, Fin (S i).length → ℝ) (L : ∀ i, Forms F (S i) (δ i))

private def flatForms : Forms F (B.flatten S) (firstBlocks F B S δ) :=
  fun i => L ((B.flattenBlockEquiv S).symm i).1 ((B.flattenBlockEquiv S).symm i).2

private def rowForms : Forms F B (refinedBlocks 𝕋 B S δ t) :=
  fun i => realValue F ψ (S i) (δ i) (L i) (t i)

/-- Carry chosen forms along equality of the full rows. This simultaneously
identifies the values of the chosen families on the real inductions. -/
private theorem carry (h : ∀ i j, Good F ψ (δ i j) (L i j))
    (C : BlockShape n) (R : BlockRefinement C) (η : ∀ i, Blocks.{u,max u v} 𝕋 (R i))
    (u₀ : ∀ i, Fin (R i).length → ℝ) (hB : B = C) (hS : HEq S R) (hδ : HEq δ η) (ht : HEq t u₀) :
    ∃ M : ∀ i, Forms F (R i) (η i), (∀ i j, Good F ψ (η i j) (M i j)) ∧
      HEq (refinedBlocks 𝕋 B S δ t) (refinedBlocks 𝕋 C R η u₀) ∧
      HEq (rowForms.{u,v} F ψ B S δ t L) (rowForms.{u,v} F ψ C R η u₀ M) ∧
      ∀ (i : Fin (B.flatten S).length) (j : Fin (C.flatten R).length), i.val = j.val →
        (B.flatten S).size i = (C.flatten R).size j ∧
        HEq (firstBlocks F B S δ i) (firstBlocks F C R η j) ∧
        HEq (flatForms.{u,v} F B S δ L i) (flatForms.{u,v} F C R η M j) := by
  cases hB
  cases hS
  cases hδ
  cases ht
  refine ⟨L,h,HEq.rfl,HEq.rfl,fun i j hij => ?_⟩
  obtain rfl := Fin.ext hij
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

private theorem inv_val {m k : ℕ} {w : Equiv.Perm (Fin m)} {r : Equiv.Perm (Fin k)}
    (h : m = k) (hr : HEq w r) (i : Fin m) (j : Fin k) (hi : i.val = j.val) :
    (w⁻¹ i).val = (r⁻¹ j).val := by
  cases h
  cases hr
  cases Fin.ext hi
  rfl

variable (σ : Equiv.Perm (Fin B.length))

local notation "Sθ" => thetaRefinement B S
local notation "δθ" => thetaRowBlocks F c hc hcont B S δ
local notation "tθ" => thetaOffsets B S t
local notation "C₀" => permutedShape B.reverse σ
local notation "R₀" => permutedRefinement B.reverse (thetaRefinement B S) σ
local notation "η₀" => (fun i : Fin B.length => δθ (σ⁻¹ i))
local notation "M₀" => (fun (i : Fin B.length) (j : Fin (BlockShape.length (R₀ i))) => L (Fin.rev (σ⁻¹ i)) (Fin.rev j))

/-- At a given flattened index, first undo the permutation of whole rows,
then undo both reversals. -/
private theorem flat_match (ρ : Equiv.Perm (Fin (B.flatten S).length))
    (hρ : HEq (refinedPermutation B.reverse Sθ σ) ρ)
    (i : Fin ((C₀).flatten R₀).length) (j : Fin (B.flatten S).length) (hij : i.val = j.val) :
    (B.flatten S).size (ρ⁻¹ j).rev = ((C₀).flatten R₀).size i ∧
    HEq (thetaBlocks F c hc hcont (B.flatten S) (firstBlocks F B S δ) (ρ⁻¹ j))
      (firstBlocks F C₀ R₀ η₀ i) ∧
    HEq (flatForms.{u,v} F B S δ L (ρ⁻¹ j).rev) (flatForms.{u,v} F C₀ R₀ η₀ M₀ i) := by
  let k := Fin.cast (permutedFlatten_length B.reverse Sθ σ) i
  let τ := refinedPermutation B.reverse Sθ σ
  have hk := inv_val (congrArg BlockShape.length (thetaFlatShape B S)) hρ k j hij
  have he := thetaFlatIndex B S (τ⁻¹ k) (ρ⁻¹ j) hk
  let a := ((C₀).flattenBlockEquiv R₀).symm i
  have he' : (B.flattenBlockEquiv S).symm (ρ⁻¹ j).rev = ⟨(σ⁻¹ a.1).rev, a.2.rev⟩ := by
    refine he.trans ?_
    let f : (Σ g, Fin (Sθ g).length) → (Σ g, Fin (S g).length) := fun b => ⟨b.1.rev,b.2.rev⟩
    exact congrArg f (permutedFlatten_index_match B.reverse Sθ σ i)
  have aux (b d : Σ g, Fin (S g).length) (h : b = d) :
      (S b.1).size b.2 = (S d.1).size d.2 ∧
      HEq (SmoothRep.pullback (glTwistContinuous c ((S b.1).size b.2) hc hcont) (δ b.1 b.2))
        (SmoothRep.pullback (glTwistContinuous c ((S d.1).size d.2) hc hcont) (δ d.1 d.2)) ∧
      HEq (L b.1 b.2) (L d.1 d.2) := by
    cases h
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact aux _ _ he'

include hψ in
private theorem matches_forms (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i))
    (hB : C₀ = B) (hS : HEq R₀ S) (hδ : HEq η₀ δ')
    (ht : HEq (fun i : Fin B.length => tθ (σ⁻¹ i)) t)
    (hL : ∀ i j, Good F ψ (δ i j) (L i j))
    (ρ : Equiv.Perm (Fin (B.flatten S).length)) (hρ : HEq (refinedPermutation B.reverse Sθ σ) ρ) :
    ∃ L' : ∀ i, Forms F (S i) (δ' i), (∀ i j, Good F ψ (δ' i j) (L' i j)) ∧
      HEq (permutedBlocks (B := B.reverse) σ (refinedBlocks 𝕋 B.reverse Sθ δθ tθ))
        (refinedBlocks 𝕋 B S δ' t) ∧
      HEq (fun i : Fin B.length => rowForms F ψ B.reverse Sθ δθ tθ
        (fun g j => L g.rev j.rev) (σ⁻¹ i)) (rowForms.{u,v} F ψ B S δ' t L') ∧
      Aligned.{u,v,z} F c hc hcont (B.flatten S) (firstBlocks F B S δ') (firstBlocks F B S δ)
        (flatForms.{u,v} F B S δ' L') (flatForms.{u,v} F B S δ L) ρ := by
  obtain ⟨L',hg,hY,hM,hflat⟩ := carry.{u,v} F ψ C₀ R₀ η₀ (fun i => tθ (σ⁻¹ i)) M₀
    (fun i => good_theta F c hc hcont ψ hψ _ _ _ (hL (σ⁻¹ i).rev)) B S δ' t hB hS hδ ht
  refine ⟨L',hg,hY,hM,fun j => ?_⟩
  have hl := (permutedFlatten_length B.reverse Sθ σ).trans
    (congrArg BlockShape.length (thetaFlatShape B S))
  let i := Fin.cast hl.symm j
  obtain ⟨hd,hπ,hl₁⟩ := flat_match.{u,v,z} F c hc hcont B S δ L σ ρ hρ i j rfl
  obtain ⟨hd',hπ',hl₂⟩ := hflat i j rfl
  exact ⟨hd.trans hd', hπ.trans hπ', hl₁.trans hl₂⟩

end Matching

section Outer

private theorem along_cast {C B : BlockShape n} (hB : C = B)
    (X W H : Blocks.{u,v} 𝕋 C) (W' H' : Blocks.{u,v} 𝕋 B)
    (N : Forms F C X) (M : Forms F C W) (M' : Forms F B W')
    (U : BlockEquivalences 𝕋 C X W)
    (q : ∀ i, (W i).representation.IntertwiningMap (H i).representation)
    (q' : ∀ i, (W' i).representation.IntertwiningMap (H' i).representation)
    (hW : HEq W W') (hH : HEq H H') (hM : HEq M M') (hq : HEq q q')
    (hU : ∀ i x, M i (U i x) = N i x) :
    ∃ (X' : Blocks.{u,v} 𝕋 B) (hX : HEq X X') (N' : Forms F B X') (_ : HEq N N')
      (U' : BlockEquivalences 𝕋 B X' W'), (∀ i x, M' i (U' i x) = N' i x) ∧
      ∀ x, PiTensorProduct.map (fun i => (q' i).toLinearMap)
        (PiTensorProduct.map (fun i => (U' i).toLinearMap) (blockTensorCast 𝕋 hB hX x)) =
        blockTensorCast 𝕋 hB hH (PiTensorProduct.map (fun i => (q i).toLinearMap)
          (PiTensorProduct.map (fun i => (U i).toLinearMap) x)) := by
  cases hB
  cases hW
  cases hH
  cases hM
  cases hq
  exact ⟨X,HEq.rfl,N,HEq.rfl,U,hU,fun _ => rfl⟩

private theorem pointwise {C B : BlockShape n} (hB : C = B)
    {X : Blocks.{u,v} 𝕋 C} {X' : Blocks.{u,v} 𝕋 B}
    {L : Forms F C X} {L' : Forms F B X'} (hX : HEq X X') (hL : HEq L L')
    (i : Fin C.length) (j : Fin B.length) (h : i.val = j.val) :
    C.size i = B.size j ∧ HEq (X i) (X' j) ∧ HEq (L i) (L' j) := by
  cases hB
  cases hX
  cases hL
  cases Fin.ext h
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

private theorem tensor_square {ι : Type} {X Y Z W : ι → Type v}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (a : ∀ i, X i →ₗ[ℂ] Y i) (q : ∀ i, Y i →ₗ[ℂ] W i)
    (b : ∀ i, X i →ₗ[ℂ] Z i) (r : ∀ i, Z i →ₗ[ℂ] W i)
    (h : ∀ i x, q i (a i x) = r i (b i x)) (x : PiTensorProduct ℂ X) :
    PiTensorProduct.map q (PiTensorProduct.map a x) =
      PiTensorProduct.map r (PiTensorProduct.map b x) := by
  have he : (fun i => (q i).comp (a i)) = fun i => (r i).comp (b i) :=
    funext fun i => LinearMap.ext (h i)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    ← PiTensorProduct.map_comp, he]

private theorem map_pair {ι : Type} {X Y Z : ι → Type v}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
    (a : ∀ i, X i →ₗ[ℂ] Y i) (q : ∀ i, Y i →ₗ[ℂ] Z i) (b : ∀ i, X i →ₗ[ℂ] Z i)
    (h : ∀ i x, q i (a i x) = b i x) (x : PiTensorProduct ℂ X) :
    PiTensorProduct.map q (PiTensorProduct.map a x) = PiTensorProduct.map b x := by
  have he : (fun i => (q i).comp (a i)) = b := funext fun i => LinearMap.ext (h i)
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, he]

/-- The two factorwise squares give a normalized identification on the outer
Levi. Keep the representations abstract here so this calculation also handles
the transports of the quotient and of the induction by the same equality. -/
private theorem on_levi (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    (Y W J J' : Blocks.{u,max u v} 𝕋 B) (Z : Blocks.{u,max u v} 𝕋 B.reverse)
    (m : Forms F B Y) (m' : Forms F B W) (l : Forms F B.reverse Z)
    (U : ∀ i : Fin B.reverse.length, Representation.Equiv
      ((Y i.rev).representation.comp (glTwist c (B.size i.rev) hc).toMonoidHom) (Z i).representation)
    (E : BlockEquivalences 𝕋 B W Y) (b : BlockEquivalences 𝕋 B J' J)
    (q : ∀ i, (Y i).representation.IntertwiningMap (J i).representation)
    (q' : ∀ i, (W i).representation.IntertwiningMap (J' i).representation)
    (qθ : ∀ i, (Z i).representation.IntertwiningMap (thetaBlocks F c hc hcont B J i).representation)
    (hB : permutedShape B.reverse σ = B)
    (hJ : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J)) J')
    (hW : HEq (permutedBlocks (B := B.reverse) σ Z) W)
    (hm : HEq (fun i : Fin B.length => l (σ⁻¹ i)) m')
    (hq : HEq (fun i : Fin B.length => qθ (σ⁻¹ i)) q')
    (hg : ∀ i, Good F ψ (Y i) (m i))
    (hu : ∀ i x, l i (U i x) = m i.rev x) (he : ∀ i x, m i (E i x) = m' i x)
    (h₁ : ∀ i x, qθ i (U i x) = q i.rev x) (h₂ : ∀ i x, q i (E i x) = b i (q' i x)) :
    ∃ (X : Blocks.{u,max u v} 𝕋 B)
      (hX : HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B Y)) X)
      (a : BlockEquivalences 𝕋 B X Y), IsLeviNormalized.{u,v,z} F c hc hcont ψ B X Y σ a ∧
      ∀ x, PiTensorProduct.map (fun i => (q i).toLinearMap)
        (leviIdentification.{u,v,z} F c hc hcont B X Y σ hB hX a x) =
        leviIdentification.{u,v,z} F c hc hcont B J' J σ hB hJ b
          (PiTensorProduct.map (fun i => (q i).toLinearMap) x) := by
  let Yθ := thetaBlocks F c hc hcont B Y
  let Jθ := thetaBlocks F c hc hcont B J
  let A := permutedBlocks (B := B.reverse) (T := 𝕋) σ Yθ
  let N : Forms F (permutedShape B.reverse σ) A := fun i => m (σ⁻¹ i).rev
  obtain ⟨X,hX,N',hN,V,hV,hcast⟩ := along_cast.{u,max u v} F hB A (permutedBlocks (T := 𝕋) (B := B.reverse) σ Z)
    (permutedBlocks (T := 𝕋) (B := B.reverse) σ Jθ) W J' N (fun i => l (σ⁻¹ i)) m' (fun i => U (σ⁻¹ i))
    (fun i => qθ (σ⁻¹ i)) q' hW hJ hm hq (fun i => hu (σ⁻¹ i))
  let a : BlockEquivalences 𝕋 B X Y := fun i => (V i).trans (E i)
  refine ⟨X,hX,a,normalized.{u,v,z} F c hc hcont ψ B X Y N' m σ hg
    (fun i => pointwise F hB hX hN i i rfl) a (fun i x => (he i (V i x)).trans (hV i x)), ?_⟩
  intro x
  let y := thetaTensor F c hc hcont B Y x
  let z := tensorReindex (B := B.reverse) Yθ σ y
  let Q := fun i => (q i).toLinearMap
  let R := fun i : Fin B.length => Q i.rev
  let T := PiTensorProduct.map (fun i => (b i).toLinearMap)
  refine (tensor_square (fun i => (a i).toLinearMap) Q
    (fun i => (q' i).toLinearMap.comp (V i).toLinearMap) (fun i => (b i).toLinearMap)
    (fun i x => h₂ i (V i x)) (blockTensorCast 𝕋 hB hX z)).trans ?_
  refine congrArg T ?_
  refine Eq.trans (map_pair (fun i => (V i).toLinearMap) (fun i => (q' i).toLinearMap)
    (fun i => (q' i).toLinearMap.comp (V i).toLinearMap) (fun _ _ => rfl)
    (blockTensorCast 𝕋 hB hX z)).symm ?_
  refine (hcast z).trans (congrArg (blockTensorCast 𝕋 hB hJ) ?_)
  refine (map_pair (fun i => (U (σ⁻¹ i)).toLinearMap) (fun i => (qθ (σ⁻¹ i)).toLinearMap)
    (fun i => R (σ⁻¹ i)) (fun i => h₁ (σ⁻¹ i)) z).trans ?_
  refine (PiTensorProduct.map_reindex R σ y).trans ?_
  exact congrArg (tensorReindex (B := B.reverse) Jθ σ) (PiTensorProduct.map_reindex Q Fin.revPerm x)

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (t : ∀ i, Fin (S i).length → ℝ) (L' : ∀ i, Forms F (S i) (δ' i))
    (L : ∀ i, Forms F (S i) (δ i)) (J' J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (q' : RowMaps F B S δ' t J') (q : RowMaps F B S δ t J) (σ : Equiv.Perm (Fin B.length))
    (e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i))

local notation "Sθ" => thetaRefinement B S
local notation "δθ" => thetaRowBlocks F c hc hcont B S δ
local notation "tθ" => thetaOffsets B S t
local notation "Y" => refinedBlocks 𝕋 B S δ t
local notation "Y₁" => refinedBlocks 𝕋 B S δ' t
local notation "Yθ" => refinedBlocks 𝕋 B.reverse Sθ δθ tθ
local notation "Jθ" => thetaBlocks F c hc hcont B J
local notation "U" => pinnedRowEquiv F c hc hcont B S δ t
local notation "M" => rowForms F ψ B S δ t L
local notation "M₁" => rowForms F ψ B S δ' t L'
local notation "Mθ" => rowForms F ψ B.reverse Sθ δθ tθ (fun g j => L (Fin.rev g) (Fin.rev j))

private theorem rows_tempered (ht : TemperedRows F B S δ) (i : Fin B.length) :
    Tempered F (S i) (δ i) := fun j => ⟨(ht i j).1,(ht i j).2.2⟩

include hψ in
private theorem row_pinned (hj : JacquetExistence.{u,max u v}) (hp : PinnedJacquetStatement.{u,max u v,z})
    (ht : TemperedRows F B S δ) (hL : ∀ i j, Good F ψ (δ i j) (L i j))
    (i : Fin B.reverse.length) (x : Y i.rev) : Mθ i (U i x) = M i.rev x := by
  let D := S i.rev
  let π := δ i.rev
  let s := fun j => (t i.rev j : ℂ)
  let f := yEquiv 𝕋 D π (t i.rev) x
  obtain ⟨P⟩ := (pinnedPullback F c hc hcont D π s).1
  refine Eq.trans ?_ (value_pinned F c hc hcont ψ hψ D π (L i.rev) hj hp
    (rows_tempered F B S δ ht i.rev) (hL i.rev) s P f)
  refine value_congr F ψ (Sθ i) (δθ i) (fun j => L i.rev j.rev)
    (s := fun j => (tθ i j : ℂ)) (t := thetaParameter s) (funext fun j => Complex.ofReal_neg _)
    (yEquiv 𝕋 (Sθ i) (δθ i) (tθ i) (U i x)) (P.equiv.toLinearEquiv f) ?_
  intro a
  exact (pinnedRowEquiv_eval F c hc hcont B S δ t i x a).trans (P.eval f a).symm

private theorem descent_product (b : BlockEquivalences 𝕋 B J' J)
    (hb : IsRowDescent.{u,v} F B S δ' δ t J' J q' q e b)
    (i : Fin B.length) (x : Y₁ i) :
    q i (productEquiv 𝕋 (D := S i) (ρ' := δ' i) (ρ := δ i) (t i) (e i) x) = b i (q' i x) := by
  let A := yEquiv 𝕋 (S i) (δ' i) (t i)
  have h := hb i (A x)
  change b i (q' i (A.symm (A x))) = _ at h
  rw [Representation.Equiv.symm_apply_apply] at h
  exact h.symm

set_option maxHeartbeats 2200000 in
include hψ in
private theorem outer_normalized (hj : JacquetExistence.{u,max u v})
    (hp : PinnedJacquetStatement.{u,max u v,z})
    (hB : permutedShape B.reverse σ = B)
    (hm : IsMatchedRows.{u,v,z} F c hc hcont B S δ t J σ q δ' J' q')
    (ht' : TemperedRows F B S δ') (ht : TemperedRows F B S δ)
    (hL' : ∀ i j, Good F ψ (δ' i j) (L' i j)) (hL : ∀ i j, Good F ψ (δ i j) (L i j))
    (hW : HEq (permutedBlocks (B := B.reverse) σ Yθ) Y₁)
    (hM : HEq (fun i : Fin B.length => Mθ (σ⁻¹ i)) M₁)
    (he : ∀ i j x, L i j (e i j x) = L' i j x)
    (b : BlockEquivalences 𝕋 B J' J) (hb : IsRowDescent.{u,v} F B S δ' δ t J' J q' q e b) :
    IsNormalizedLeviQuotient.{u,v,z} F c hc hcont ψ B S δ t J' J q σ b := by
  obtain ⟨_,hJ,qθ,hpin,hq⟩ := hm
  let E : BlockEquivalences 𝕋 B Y₁ Y := fun i =>
    productEquiv 𝕋 (D := S i) (ρ' := δ' i) (ρ := δ i) (t i) (e i)
  have hg (i) : Good F ψ (Y i) (M i) := realValue_good F ψ (S i) (δ i) (L i) hj
    (rows_tempered F B S δ ht i) (hL i) (t i)
  have hE (i) (x : Y₁ i) : M i (E i x) = M₁ i x :=
    realValue_map F c hc hcont ψ hψ (S i) (δ i) (L i) hj hp (rows_tempered F B S δ ht i)
      (hL i) (δ' i) (L' i) (rows_tempered F B S δ' ht' i) (hL' i) (e i) (he i) (t i) x
  refine ⟨hB,hJ,?_⟩
  exact on_levi.{u,v,z} F c hc hcont ψ B σ Y Y₁ J J' Yθ M M₁ Mθ (fun i => U i) E b q q' qθ
    hB hJ hW hM hq hg (row_pinned.{u,v,z} F c hc hcont ψ hψ B S δ t L hj hp ht hL) hE
    ((isPinnedRows_iff F c hc hcont B S δ t J q qθ).mp hpin)
    (descent_product.{u,v} F B S δ' δ t J' J q' q e b hb)

end Outer

private theorem common (hp : PinnedJacquetStatement.{u,max u v,z}) :
    RowNormalizationStatement.{u,v,z} := by
  intro hj p _ F K _ _ c hc hcont ψ n _ hψ B A σ ρ hmatch hρ δ' δ J' J q' q ht hm he₀
  obtain ⟨e₀⟩ := he₀
  obtain ⟨hS,hw,hh⟩ := matchedRows.{u,v,z} F c hc hcont A σ hmatch
  have ht' := ((hh δ J q).2 δ' J' q' hm).1 ht
  choose L hL using fun i j => good_exists F ψ ((A.rows i).positive j) (δ i j)
    (ht i j).1 (ht i j).2.2
  obtain ⟨L',hL',hW,hM,ha⟩ := matches_forms.{u,v,z} F c hc hcont ψ hψ B A.rows δ A.rowWeights
    L σ δ' hmatch.1 hS hm.1 hw hL ρ hρ
  choose e he using fun i j => scale F ψ ((A.rows i).positive j) (δ' i j) (δ i j)
    (ht i j).1 (ht i j).2.2 (hL' i j) (hL i j) (e₀ i j)
  let π := firstBlocks F B A.rows δ
  let π' := firstBlocks F B A.rows δ'
  let l := flatForms.{u,v} F B A.rows δ L
  let l' := flatForms.{u,v} F B A.rows δ' L'
  let a := firstEquivalences.{u,v} F B A.rows δ' δ e
  let r := A.secondOrder
  have hg (i) : Good F ψ (π i) (l i) := hL (A.label i).1 (A.label i).2
  have hmap (i) (x : π' i) : l i (a i x) = l' i x := he (A.label i).1 (A.label i).2 x
  refine ⟨e,normalized.{u,v,z} F c hc hcont ψ A.first π' π l' l ρ hg ha a hmap, ?_, ?_⟩
  · exact normalized.{u,v,z} F c hc hcont ψ (permutedShape A.first r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π) (fun i => l' (r i)) (fun i => l (r i))
      (r⁻¹ * ρ * thetaWeyl r) (fun i => hg (r i))
      (aligned_reorder.{u,v,z} F c hc hcont A.first π' π l' l ρ ha r)
      (reorderedEquivalences F.canonicalTopologicalData A.first π' π a r) (fun i => hmap (r i))
  · exact outer_normalized.{u,v,z} F c hc hcont ψ hψ B A.rows δ' δ A.rowWeights L' L J' J q' q σ e
      hj hp hmatch.1 hm ht' ht hL' hL hW hM he

end RowNormalization

/-- Simultaneous normalization in both block orders and on the inducing Levi
for every descent to the row quotients. -/
theorem rowNormalization : RowNormalizationStatement.{u,v,z} :=
  RowNormalization.common.{u,v,z} pinnedJacquet.{u,max u v,z}

end Langlands.Endoscopy.TwistedGL
