import Langlands.Endoscopy.UntwistedGL.StringIdentityStatement
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Assembly
import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetProof
import Langlands.Endoscopy.TwistedGL.TemperedInductionWhittakerProof
import Langlands.Endoscopy.TwistedGL.StringProjectionProof
import Langlands.Representation.NormalizedIntertwining.RefinedPermutationTransport
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Common Whittaker normalization and the identity on centered strings -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric NormalizedIntertwining HarmonicAnalysis Whittaker TwistedGL
open GenericIntertwining.BlockModels GenericIntertwining.BlockLine FiniteTensor MeasureTheory
open GenericIntertwining (Flat JacquetCell)

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace Normalization

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : UnitaryAdditiveCharacter F.Carrier) {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

/- The block rescaling and product calculations are the untwisted versions of
   the factor lemmas in `TwistedGL.RowNormalizationProof`. -/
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

private theorem normalized {D : BlockShape n} {π' π : Blocks.{u,max u v} 𝕋 D}
    (w : Equiv.Perm (Fin D.length)) (e : BlockEquivalences 𝕋 D π' π)
    (hD : permutedShape D w = D) (hπ : HEq (permutedBlocks w π) π')
    (L' : Forms F D π') (L : Forms F D π)
    (hL : ∀ i, Good F ψ (π i) (L i)) (hL' : HEq (fun i => L (w⁻¹ i)) L')
    (he : ∀ i x, L i (e i x) = L' i x) : LeviNormalized.{u,v} F ψ D π' π w e := by
  have hp := product_good F ψ D π L hL
  refine ⟨hD, hπ, ⟨_, hp.2⟩, hp.1, fun x => ?_⟩
  let z := tensorReindex π w x
  have he' : (fun i => (L i).comp (e i).toLinearMap) = L' :=
    funext fun i => LinearMap.ext (he i)
  refine (productFunctional_map L (fun i => (e i).toLinearMap) (blockTensorCast 𝕋 hD hπ z)).trans ?_
  rw [he', product_cast F hD hπ hL']
  exact product_reindex L w x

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

/-- Compare the two Jacquet families along a decreasing line through the
specified parameter. This includes the real parameters of the standards. -/
private theorem value_map (π' : Blocks.{u,v} 𝕋 D) (L' : Forms F D π')
    (ht : Tempered F D π) (h : ∀ i, Good F ψ (π i) (L i))
    (ht' : Tempered F D π') (h' : ∀ i, Good F ψ (π' i) (L' i))
    (e : BlockEquivalences 𝕋 D π' π) (he : ∀ i x, L i (e i x) = L' i x)
    (s₀ : Fin D.length → ℂ) (f : induced 𝕋 D π' s₀) :
    value F ψ D π L s₀ (induceBlocks 𝕋 D π' π e s₀ f) = value F ψ D π' L' s₀ f := by
  let Ω := family F ψ D π L
  let Ω' := family F ψ D π' L'
  have hΩ := family_spec F ψ D π L jacquetExistence ht h
  have hΩ' := family_spec F ψ D π' L' jacquetExistence ht' h'
  have heL : (fun i => (L i).comp (e i).toLinearMap) = L' :=
    funext fun i => LinearMap.ext (he i)
  have he (x : BlockTensor 𝕋 D π') :
      productFunctional L (PiTensorProduct.map (fun i => (e i).toLinearMap) x) =
        productFunctional L' x := by rw [productFunctional_map, heL]
  let d : Fin D.length → ℂ := fun i => -(i.val : ℂ)
  have hd : StrictAnti (fun i => (d i).re) := by
    intro i j hij
    simp only [d, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  obtain ⟨A, ha, hA⟩ := hΩ.continues s₀ d hd
  obtain ⟨A', ha', hA'⟩ := hΩ'.continues s₀ d hd
  obtain ⟨t, ht, ht'⟩ := (hA.and hA').exists
  let S := fun s => extendParameterEquiv π' s₀ s f
  let Y := fun s => source F D π' s (S s)
  let Z := fun s => source F D π s (induceBlocks 𝕋 D π' π e s (S s))
  have hZ (s : Fin D.length → ℂ) (g : GeneralLinear n F.Carrier) :
      (standard F D).eval (leviAction F D π s) (Z s) g =
        PiTensorProduct.map (fun i => (e i).toLinearMap)
          ((standard F D).eval (leviAction F D π' s) (Y s) g) := by
    dsimp only [Z, Y]
    rw [source_eval, source_eval]
    rfl
  have hf : Flat (standard F D) (maximalCompact 𝕋 n)
      (fun z => leviAction F D π' (s₀ + parameter d z)) (fun z => Y (s₀ + parameter d z)) := by
    intro z k hk
    have hh (s) : inducedEval (S s) k = inducedEval f k :=
      congrFun (compactRestriction_extendParameterEquiv s₀ s f) ⟨k, hk⟩
    exact (source_eval F D π' _ _ k).trans ((hh _).trans
      ((hh _).symm.trans (source_eval F D π' _ _ k).symm))
  have hg : Flat (standard F D) (maximalCompact 𝕋 n)
      (fun z => leviAction F D π (s₀ + parameter d z)) (fun z => Z (s₀ + parameter d z)) := by
    intro z k hk
    rw [hZ, hZ]
    exact congrArg _ (hf z k hk)
  have h0 : (Ω (s₀ + parameter d 0)).val (Z (s₀ + parameter d 0)) =
      (Ω' (s₀ + parameter d 0)).val (Y (s₀ + parameter d 0)) := by
    apply (ha.analytic _ hg).eqOn_of_preconnected_of_eventuallyEq
      (ha'.analytic _ hf) ha.connected (ha.region ht) _ ha.zero
    filter_upwards [ha.openRegion.mem_nhds ht, ha'.openRegion.mem_nhds ht'] with z hz hz'
    refine (ha.integral z hz (Z (s₀ + parameter d z))).2.symm.trans (Eq.trans ?_
      (ha'.integral z hz' (Y (s₀ + parameter d z))).2)
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun a => by simp only [JacquetCell.integrand, hZ, he]
  have hdz : s₀ + parameter d 0 = s₀ := by ext i; simp [parameter]
  have hS : S s₀ = f := compactRestriction_injective s₀ (compactRestriction_extendParameterEquiv s₀ s₀ f)
  rw [hdz] at h0
  simp only [Z, Y, hS] at h0
  exact h0

private theorem realValue_map (π' : Blocks.{u,v} 𝕋 D) (L' : Forms F D π')
    (ht : Tempered F D π) (h : ∀ i, Good F ψ (π i) (L i))
    (ht' : Tempered F D π') (h' : ∀ i, Good F ψ (π' i) (L' i))
    (e : BlockEquivalences 𝕋 D π' π) (he : ∀ i x, L i (e i x) = L' i x)
    (t : Fin D.length → ℝ) (x : (𝕋).twistedProductInduced D π' t) :
    realValue F ψ D π L t (productEquiv 𝕋 (D := D) (ρ' := π') (ρ := π) t e x) =
      realValue F ψ D π' L' t x := by
  let s := fun j => (t j : ℂ)
  let f := yEquiv 𝕋 D π' t x
  let g := induceBlocks 𝕋 D π' π e s f
  change value F ψ D π L s (yEquiv 𝕋 D π t ((yEquiv 𝕋 D π t).symm g)) = value F ψ D π' L' s f
  rw [Representation.Equiv.apply_symm_apply]
  exact value_map F ψ D π L π' L' ht h ht' h' e he s f

end Families

section Blocks

/-- Choice depends on the representation alone, so reindexing automatically
transports this system of forms. -/
private def forms (D : BlockShape n) (π : Blocks.{u,v} 𝕋 D) : Forms F D π :=
  fun i => Classical.epsilon (Good F ψ (π i))

private theorem forms_good {D : BlockShape n} {π : Blocks.{u,v} 𝕋 D}
    (ht : Tempered F D π) (i : Fin D.length) : Good F ψ (π i) (forms F ψ D π i) :=
  Classical.epsilon_spec (good_exists F ψ (D.positive i) (π i) (ht i).1 (ht i).2)

private theorem forms_heq {D E : BlockShape n} {π : Blocks.{u,v} 𝕋 D} {τ : Blocks.{u,v} 𝕋 E}
    (h : D = E) (hπ : HEq π τ) : HEq (forms F ψ D π) (forms F ψ E τ) := by
  cases h
  cases hπ
  rfl

private theorem choose_maps {D : BlockShape n} {π' π : Blocks.{u,v} 𝕋 D}
    (ht : Tempered F D π) (ht' : Tempered F D π') (a : BlockEquivalences 𝕋 D π' π) :
    ∃ e : BlockEquivalences 𝕋 D π' π, ∀ i x, forms F ψ D π i (e i x) = forms F ψ D π' i x := by
  choose e he using fun i => scale F ψ (D.positive i) (π' i) (π i) (ht i).1 (ht i).2
    (forms_good F ψ ht' i) (forms_good F ψ ht i) (a i)
  exact ⟨e, he⟩

private theorem tempered_cast {D E : BlockShape n} {π : Blocks.{u,v} 𝕋 D} {τ : Blocks.{u,v} 𝕋 E}
    (h : D = E) (hπ : HEq π τ) (ht : Tempered F D π) : Tempered F E τ := by
  cases h
  cases hπ
  exact ht

private theorem common (ν : LocalFactor.PadicAbelian.SelfDualHaar 𝕋 ψ)
    (he : EqualExponentStatement.{u,v}) (hn : 0 < n) (B : BlockShape n) :
    CommonShiftIdentity.{u,v} F ψ ν B := by
  intro π' π σ ht hB hπ h
  obtain ⟨a⟩ := h
  have ht' := tempered_cast F hB hπ (fun i => ht (σ⁻¹ i))
  obtain ⟨e, heq⟩ := choose_maps F ψ ht ht' a
  have hl := normalized.{u,v} F ψ σ e hB hπ _ _ (forms_good F ψ ht) (forms_heq F ψ hB hπ) heq
  refine ⟨e, hl, fun s => he F ψ ν hn B π' π σ e (fun _ => s) ht ?_ rfl (fun _ _ => rfl) hl⟩
  intro i
  refine (blockRankIso_of_index_eq π (σ.symm_apply_apply i).symm).trans ?_
  refine (blockRankIso_of_heq hB hπ (σ i) (σ i) rfl).trans ?_
  exact _root_.Langlands.Classification.RankIso.of_iso (SmoothRep.mkIso (e (σ i)))

end Blocks

section Sorting

private theorem permute_congr {D E : BlockShape n} {π : Blocks.{u,v} 𝕋 D} {τ : Blocks.{u,v} 𝕋 E}
    (h : D = E) (hπ : HEq π τ)
    (a : Equiv.Perm (Fin D.length)) (b : Equiv.Perm (Fin E.length)) (ha : HEq a b) :
    permutedShape D a = permutedShape E b ∧ HEq (permutedBlocks a π) (permutedBlocks b τ) := by
  cases h
  cases hπ
  cases ha
  exact ⟨rfl, HEq.rfl⟩

private theorem sorted {D : BlockShape n} {π' π : Blocks.{u,max u v} 𝕋 D}
    (w r : Equiv.Perm (Fin D.length)) (e : BlockEquivalences 𝕋 D π' π)
    (hD : permutedShape D w = D) (hπ : HEq (permutedBlocks w π) π') (ht : Tempered F D π)
    (he : ∀ i x, forms F ψ D π i (e i x) = forms F ψ D π' i x) :
    LeviNormalized.{u,v} F ψ (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (r⁻¹ * w * r) (reorderedEquivalences 𝕋 D π' π e r) := by
  obtain ⟨h₁, h₂⟩ := permute_congr F hD hπ r⁻¹ r⁻¹ HEq.rfl
  have hw : r⁻¹ * w * r * r⁻¹ = r⁻¹ * w := mul_inv_cancel_right _ _
  have hs : permutedShape (permutedShape D r⁻¹) (r⁻¹ * w * r) = permutedShape D r⁻¹ := by
    change permutedShape D (r⁻¹ * w * r * r⁻¹) = _
    rw [hw]
    exact h₁
  have hδ : HEq (permutedBlocks (B := permutedShape D r⁻¹) (T := 𝕋)
      (r⁻¹ * w * r) (permutedBlocks r⁻¹ π))
      (permutedBlocks r⁻¹ π') := by
    change HEq (permutedBlocks (r⁻¹ * w * r * r⁻¹) π) _
    rw [hw]
    exact h₂
  exact normalized.{u,v} F ψ _ _ hs hδ _ _ (forms_good F ψ (D := permutedShape D r⁻¹)
    (π := permutedBlocks r⁻¹ π) (fun i => ht (r⁻¹⁻¹ i))) (forms_heq F ψ hs hδ)
      (fun i => he (r⁻¹⁻¹ i))

end Sorting

section Rows

variable (B : BlockShape n) (S : BlockRefinement B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i))
    (t : ∀ i, Fin (S i).length → ℝ)

private def rowForms : Forms F B (refinedBlocks 𝕋 B S δ t) :=
  fun i => realValue F ψ (S i) (δ i) (forms F ψ (S i) (δ i)) (t i)

/-- Transport all the row data together. In particular, the Jacquet forms
on equal standard modules are the same choices. -/
private theorem carry (Q : RowFamilies F B S δ (rowReversals B S))
    (D : BlockShape n) (R : BlockRefinement D) (κ : ∀ i, Blocks.{u,max u v} 𝕋 (R i))
    (s : ∀ i, Fin (R i).length → ℝ)
    (h : B = D) (hS : HEq S R) (ht : HEq t s) (hδ : HEq δ κ) :
    (∃ Q' : RowFamilies F D R κ (rowReversals D R), HEq Q Q') ∧
    (TemperedRows F B S δ → TemperedRows F D R κ) ∧
    B.flatten S = D.flatten R ∧ HEq (firstBlocks F B S δ) (firstBlocks F D R κ) ∧
    HEq (refinedBlocks 𝕋 B S δ t) (refinedBlocks 𝕋 D R κ s) ∧
    HEq (rowForms.{u,v} F ψ B S δ t) (rowForms.{u,v} F ψ D R κ s) := by
  cases h
  cases hS
  cases ht
  cases hδ
  exact ⟨⟨Q, HEq.rfl⟩, id, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem row_tempered (ht : TemperedRows F B S δ) (i : Fin B.length) :
    Tempered F (S i) (δ i) := fun j => ⟨(ht i j).1, (ht i j).2.2⟩

private theorem together (Q : RowFamilies F B S δ (rowReversals B S))
    (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i))
    (σ : Equiv.Perm (Fin B.length)) (r : Equiv.Perm (Fin (B.flatten S).length))
    (ht : TemperedRows F B S δ) (hs : StabilizesRows.{u,v} F B S δ' δ t σ) :
    ∃ (Q' : RowFamilies F B S δ' (rowReversals B S))
      (e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)),
      let π' := firstBlocks F B S δ'
      let π := firstBlocks F B S δ
      let a := firstEquivalences.{u,v} F B S δ' δ e
      PermutedRows.{u,v} F B S δ' δ t Q' Q σ ∧
      StandardNormalized.{u,v} F ψ B S δ' δ t σ e ∧
      LeviNormalized.{u,v} F ψ (permutedShape (B.flatten S) r⁻¹)
        (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
        (r⁻¹ * refinedPermutation B S σ * r) (reorderedEquivalences 𝕋 (B.flatten S) π' π a r) := by
  obtain ⟨hB, hS, hv, hδ, ⟨a⟩⟩ := hs
  obtain ⟨⟨Q', hQ⟩, ht', hD, hπ, hY, hL⟩ := carry.{u,v} F ψ
    (permutedShape B σ) (permutedRefinement B S σ) (fun i => δ (σ⁻¹ i))
    (fun i => t (σ⁻¹ i)) (fun i => Q (σ⁻¹ i)) B S δ' t hB hS hv hδ
  have h₁ := row_tempered.{u,v} F B S δ ht
  have h₂ := row_tempered.{u,v} F B S δ' (ht' (fun i => ht (σ⁻¹ i)))
  choose e he using fun i => choose_maps F ψ (h₁ i) (h₂ i) (a i)
  refine ⟨Q', e, ⟨hB, hS, hv, hδ, hQ⟩, ?_, ?_⟩
  · refine normalized.{u,v} F ψ σ _ hB hY (rowForms.{u,v} F ψ B S δ' t)
      (rowForms.{u,v} F ψ B S δ t) ?_ hL ?_
    · intro i
      exact realValue_good F ψ _ _ _ jacquetExistence (h₁ i) (forms_good F ψ (h₁ i)) _
    · intro i x
      exact realValue_map F ψ _ _ _ _ _ (h₁ i) (forms_good F ψ (h₁ i))
        (h₂ i) (forms_good F ψ (h₂ i)) (e i) (he i) (t i) x
  · refine sorted.{u,v} F ψ (refinedPermutation B S σ) r _
      ((permutedShape_flatten B S σ).symm.trans hD)
      ((permutedFlatten_family_heq B S σ 𝕋 δ).symm.trans hπ) ?_ ?_
    · exact fun k => h₁ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2
    · exact fun k => he ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2

end Rows

end Normalization

theorem stringIdentity : StringIdentityStatement.{u,v} := by
  intro he hr p _ F ψ ν n hn B
  refine ⟨Normalization.common.{u,v} F ψ ν he hn B, ?_⟩
  intro A τ hτ S δ t r D π H
  obtain ⟨hv, _, hord, ht, ⟨J₀, hJ₀⟩, hex, _, hstd⟩ :=
    stringProjection.{u,v} F ψ ν hn A τ hτ
  refine ⟨hex, ?_⟩
  intro Q hQ J
  have hu := (hstd J₀ hJ₀ Q hQ).2.2.2.1
  refine ⟨hu, ?_⟩
  intro δ' σ hs
  obtain ⟨Q', e, hp, ha, hl⟩ := Normalization.together.{u,v} F ψ B S δ t Q δ' σ r ht hs
  exact ⟨Q', e, hp, ha, hl, hr he F ψ ν hn B S δ' δ t Q' Q σ r e hp ht hv hQ hu hord hl⟩

end Langlands.Endoscopy.UntwistedGL
