import Langlands.Endoscopy.UntwistedGL.IdentityStatement
import Langlands.Endoscopy.UntwistedGL.ConsumerProof
import Langlands.Endoscopy.UntwistedGL.EqualExponentReductionProof
import Langlands.Endoscopy.UntwistedGL.CoTemperedRowsProof
import Langlands.Endoscopy.UntwistedGL.StringIdentityProof
import Langlands.Endoscopy.TwistedGL.EqualInversionShiftProof
import Langlands.Endoscopy.TwistedGL.LeviTensorNormalizationStatement
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Assembly
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSliceProof
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientProof
import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance
import Langlands.Representation.RankinSelberg.WhittakerTypeEquivalence
import Langlands.Representation.TensorProduct.FunctionalSliceComparison

/-! # The untwisted identity on normalized sections -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL Whittaker
open GenericIntertwining.BlockModels
open _root_.Langlands.Endoscopy.Classification (ParabolicModel)

universe u v

set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2

section

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n)

local notation "𝕋" => F.canonicalTopologicalData

section Uniqueness

variable {F ψ B}
variable {π' π : Blocks.{u,max u v} F.canonicalTopologicalData B} {σ : Equiv.Perm (Fin B.length)}

private abbrev LeviForms (ψ : UnitaryAdditiveCharacter F.Carrier) (π : Blocks.{u,max u v} 𝕋 B) :=
  functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
    (leviTensor 𝕋 B π 0).representation

/-- Restrict a Levi functional to one slot using the corresponding copy of
the upper unipotent group inside the Levi. -/
private theorem slot_mem (ω : LeviForms.{u,v} (F := F) (B := B) ψ π) (y : ∀ i, (π i : Type (max u v)))
    (i : Fin B.length) : (ω.val.compMultilinearMap (PiTensorProduct.tprod ℂ)).toLinearMap y i ∈
      functionals (upperUnipotent (B.size i) F.Carrier)
        (entrywiseCharacter ψ.complex (B.size i)) (π i).representation := by
  intro g x
  let a : ∀ j, upperUnipotent (B.size j) F.Carrier := Pi.mulSingle i g
  let m : leviUpperUnipotent (F := F.Carrier) B :=
    ⟨fun j => (a j).val, fun j _ => (a j).property⟩
  have he := ω.property m (PiTensorProduct.tprod ℂ (Function.update y i x))
  rw [TwistedGL.leviTensor_zero_tprod, leviWhittakerCharacter_apply, Units.coe_prod] at he
  have ha : (fun j => (π j).representation (a j) (Function.update y i x j)) =
      Function.update y i ((π i).representation g x) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [a]
    · simp [a, h]
  have hχ : (∏ j, (entrywiseCharacter ψ.complex (B.size j) (a j) : ℂ)) =
      (entrywiseCharacter ψ.complex (B.size i) g : ℂ) := by
    rw [Fintype.prod_eq_single i]
    · simp [a]
    · intro j hj
      simp [a, hj]
  change ω.val (PiTensorProduct.tprod ℂ
    (fun j => (π j).representation (a j) (Function.update y i x j))) =
    (∏ j, (entrywiseCharacter ψ.complex (B.size j) (a j) : ℂ)) *
      ω.val (PiTensorProduct.tprod ℂ (Function.update y i x)) at he
  rw [ha, hχ] at he
  exact he

private theorem levi_proportional (hb : HasWhittakerBlocks.{u,v} F ψ B π)
    (ω ℓ : LeviForms.{u,v} (F := F) (B := B) ψ π) (hω : ω.val ≠ 0) : ∃ a : ℂ, ℓ.val = a • ω.val := by
  let L (f : LeviForms.{u,v} (F := F) (B := B) ψ π) :=
    (show Module.Dual ℂ (BlockTensor 𝕋 B π) from f.val).compMultilinearMap (PiTensorProduct.tprod ℂ)
  obtain ⟨x, hx⟩ : ∃ x, L ω x ≠ 0 := by
    by_contra! hz
    apply hω
    exact PiTensorProduct.ext (MultilinearMap.ext hz)
  let a := L ℓ x / L ω x
  refine ⟨a, PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)⟩
  refine multilinear_eq_mul_of_slot_comparisons (L ω) (L ℓ) ?_ a x hx
    (div_mul_cancel₀ (L ℓ x) hx).symm y
  intro b i h
  obtain ⟨Ω, _, hs⟩ := (hb i).2
  obtain ⟨d, hd⟩ := hs ⟨_, slot_mem ω b i⟩
  obtain ⟨e, he⟩ := hs ⟨_, slot_mem ℓ b i⟩
  have hd' : (L ω).toLinearMap b i = d • Ω.val := congrArg Subtype.val hd
  have he' : (L ℓ).toLinearMap b i = e • Ω.val := congrArg Subtype.val he
  have hd0 : d ≠ 0 := fun h0 => h (hd'.trans (by rw [h0, zero_smul]))
  exact ⟨e / d, by rw [he', hd', smul_smul, div_mul_cancel₀ _ hd0]⟩

/-- Whittaker normalization determines the tensor map even if the individual
block identifications can be rescaled with product one. -/
theorem LeviNormalized.tensor_eq {e e' : BlockEquivalences 𝕋 B π' π}
    (he : LeviNormalized.{u,v} F ψ B π' π σ e)
    (he' : LeviNormalized.{u,v} F ψ B π' π σ e')
    (hb : HasWhittakerBlocks.{u,v} F ψ B π) :
    PiTensorProduct.map (fun i => (e i).toLinearMap) =
      PiTensorProduct.map (fun i => (e' i).toLinearMap) := by
  obtain ⟨h, hπ, ω, hω, hfix⟩ := he
  obtain ⟨_, _, ℓ, hℓ, hfix'⟩ := he'
  choose a ha using fun i =>
    (hb i).1 ((e i).toIntertwiningMap.comp (e' i).symm.toIntertwiningMap)
  have hmap : PiTensorProduct.map (fun i => (e i).toLinearMap) =
      (∏ i, a i) • PiTensorProduct.map (fun i => (e' i).toLinearMap) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    have hy : (fun i => (e i).toLinearMap (y i)) = (fun i => a i • (e' i).toLinearMap (y i)) := by
      funext i
      have hi : e i ((e' i).symm (e' i (y i))) = a i • e' i (y i) := ha i (e' i (y i))
      rwa [Representation.Equiv.symm_apply_apply] at hi
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LinearMap.smul_apply, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      hy, MultilinearMap.map_smul_univ]
  obtain ⟨c, hc⟩ := levi_proportional hb ω ℓ hω
  obtain ⟨x, hx⟩ : ∃ x : BlockTensor 𝕋 B π, ℓ.val x ≠ 0 := by
    by_contra! hz
    exact hℓ (LinearMap.ext hz)
  have hfixℓ : ℓ.val (PiTensorProduct.map (fun i => (e i).toLinearMap)
      (blockTensorCast 𝕋 h hπ (tensorReindex π σ x))) = ℓ.val x := by
    rw [hc, LinearMap.smul_apply, hfix, LinearMap.smul_apply]
  erw [hmap, LinearMap.smul_apply, map_smul, hfix', smul_eq_mul] at hfixℓ
  have hp : (∏ i, a i) = 1 := mul_right_cancel₀ hx (hfixℓ.trans (one_mul _).symm)
  rw [hmap, hp, one_smul]

end Uniqueness

section Quotient

variable {F ψ ν B}
variable {S : BlockRefinement B}
    {δ' δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (S i)}
    {t : ∀ i, Fin (S i).length → ℝ} {σ : Equiv.Perm (Fin B.length)}
    {Q' : RowFamilies F B S δ' (rowReversals B S)}
    {Q : RowFamilies F B S δ (rowReversals B S)}

private theorem transport_scalar {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (Y : ρ.Equiv τ) (hτ : ∀ f : τ.IntertwiningMap τ, ∃! c : ℂ, ∀ y, f y = c • y)
    (f : ρ.IntertwiningMap ρ) : ∃ c : ℂ, ∀ x, f x = c • x := by
  obtain ⟨c, hc, _⟩ := hτ (Y.toIntertwiningMap.comp (f.comp Y.symm.toIntertwiningMap))
  refine ⟨c, fun x => Y.injective ?_⟩
  have he : Y (f (Y.symm (Y x))) = c • Y x := hc (Y x)
  rwa [Representation.Equiv.symm_apply_apply, ← map_smul] at he

private theorem standard_blocks (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ht : TemperedRows F B S δ) (hs : ∀ i, Antitone (t i)) :
    HasWhittakerBlocks.{u,v} F ψ B (refinedBlocks 𝕋 B S δ t) := by
  intro i
  let s := fun j => (t i j : ℂ)
  let Y := yEquiv 𝕋 (S i) (δ i) (t i)
  have htemp : ∀ j, (δ i j).representation.IsIrreducible ∧
      (𝕋).IsTempered (δ i j).representation := fun j => ⟨(ht i j).1, (ht i j).2.2⟩
  constructor
  · exact transport_scalar Y
      (standardEndomorphism.{u,v} F 𝕋 (B.positive i) (S i) (δ i) s htemp (hs i))
  · obtain ⟨Ω, hΩ, hspan⟩ := temperedInductionWhittaker.{u,max u v} F ψ (B.positive i)
      (S i) (δ i) s htemp
    let L := functionalsCongr (N := upperUnipotent (B.size i) F.Carrier)
      (θ := entrywiseCharacter ψ.complex (B.size i)) Y
    refine ⟨L.symm Ω, (map_ne_zero_iff L.symm L.symm.injective).mpr hΩ, ?_⟩
    intro ℓ
    obtain ⟨c, hc⟩ := hspan (L ℓ)
    exact ⟨c, by apply L.injective; rw [map_smul, L.apply_symm_apply, hc]⟩

/-- The identity for the descent of normalized weight-space maps also
holds for any equivalences of the row standards with Whittaker normalization
and a compatible descent. -/
theorem BlockIdentity.of_standard
    (ht : TemperedRows F B S δ) (hs : ∀ i, Antitone (t i))
    {e : ∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)}
    (hn : StandardNormalized.{u,v} F ψ B S δ' δ t σ e) :
    let J₁ := rowImages.{u,v} F B S δ' t Q'
    let J₂ := rowImages.{u,v} F B S δ t Q
    let q₁ := imageRowMaps.{u,v} F B S δ' t Q'
    let q₂ := imageRowMaps.{u,v} F B S δ t Q
    ∀ {b b' : BlockEquivalences 𝕋 B J₁ J₂},
    DescendsOnRows.{u,v} F B S δ' δ t Q' Q e b →
    BlockIdentity.{u,v} F ψ ν B J₁ J₂ σ b 0 →
    ∀ {a : BlockEquivalences 𝕋 B (refinedBlocks 𝕋 B S δ' t) (refinedBlocks 𝕋 B S δ t)},
    LeviNormalized.{u,v} F ψ B (refinedBlocks 𝕋 B S δ' t) (refinedBlocks 𝕋 B S δ t) σ a →
    (∀ i x, b' i (q₁ i x) = q₂ i (a i x)) →
    BlockIdentity.{u,v} F ψ ν B J₁ J₂ σ b' 0 := by
  intro J₁ J₂ q₁ q₂ b b' hd hi a ha hd'
  let A := fun i => productEquiv 𝕋 (D := S i) (ρ' := δ' i) (ρ := δ i) (t i) (e i)
  have hA : PiTensorProduct.map (fun i => (A i).toLinearMap) =
      PiTensorProduct.map (fun i => (a i).toLinearMap) :=
    LeviNormalized.tensor_eq hn ha (standard_blocks ψ ht hs)
  have hq (i) (x) : b i (q₁ i x) = q₂ i (A i x) := by
    let Y := yEquiv 𝕋 (S i) (δ' i) (t i)
    have h := hd i (Y x)
    change b i (q₁ i (Y.symm (Y x))) = q₂ i (A i x) at h
    rwa [Representation.Equiv.symm_apply_apply] at h
  have hb : PiTensorProduct.map (fun i => (b i).toLinearMap) =
      PiTensorProduct.map (fun i => (b' i).toLinearMap) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    choose x hx using fun i =>
      blockImageQuot_surjective 𝕋 (S i) (δ' i) Fin.revPerm (t i) (Q' i) (y i)
    have h₁ : (fun i => (b i).toLinearMap (y i)) = (fun i => q₂ i (A i (x i))) :=
      funext fun i => (congrArg (b i) (hx i).symm).trans (hq i (x i))
    have h₂ : (fun i => (b' i).toLinearMap (y i)) = (fun i => q₂ i (a i (x i))) :=
      funext fun i => (congrArg (b' i) (hx i).symm).trans (hd' i (x i))
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, h₁, h₂]
    have h := congrArg (PiTensorProduct.map fun i => (q₂ i).toLinearMap)
      (LinearMap.congr_fun hA (PiTensorProduct.tprod ℂ x))
    simp only [PiTensorProduct.map_tprod] at h
    exact h
  have hI : induceBlocks 𝕋 B J₁ J₂ b 0 = induceBlocks 𝕋 B J₁ J₂ b' 0 := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    exact induced_ext 𝕋 fun g => LinearMap.congr_fun hb (inducedEval f g)
  exact ⟨hi.1, fun R hR => by rw [← hI]; exact hi.2 R hR⟩

end Quotient

/-- Apply the string identity using only the normalization on the row
standards for the given family. The auxiliary maps on weight spaces need
not induce that particular family. -/
theorem StringIdentity.standard_descent (hi : StringIdentity.{u,v} F ψ ν B) (hn : 0 < n)
    (A : Strings B) (τ : A.Series.{u,v} F) (hτ : A.DiscreteSeries F τ)
    (σ : Equiv.Perm (Fin B.length)) :
    let S := A.rows
    let δ := A.weightBlocks F τ
    let t := A.rowWeights
    ∀ (δ' : ∀ i, Blocks.{u,max u v} 𝕋 (S i))
      (Q' : RowFamilies F B S δ' (rowReversals B S))
      (Q : RowFamilies F B S δ (rowReversals B S)),
    RegularRows F B S δ (rowReversals B S) t ψ ν Q →
    PermutedRows.{u,v} F B S δ' δ t Q' Q σ →
    Nonempty (∀ i, BlockEquivalences 𝕋 (S i) (δ' i) (δ i)) →
    let J' := rowImages.{u,v} F B S δ' t Q'
    let J := rowImages.{u,v} F B S δ t Q
    let q' := imageRowMaps.{u,v} F B S δ' t Q'
    let q := imageRowMaps.{u,v} F B S δ t Q
    ∀ (a : BlockEquivalences 𝕋 B (refinedBlocks 𝕋 B S δ' t) (refinedBlocks 𝕋 B S δ t))
      (b : BlockEquivalences 𝕋 B J' J),
    LeviNormalized.{u,v} F ψ B (refinedBlocks 𝕋 B S δ' t) (refinedBlocks 𝕋 B S δ t) σ a →
    (∀ i x, b i (q' i x) = q i (a i x)) → BlockIdentity.{u,v} F ψ ν B J' J σ b 0 := by
  dsimp only
  intro δ' Q' Q hQ hp he a b ha hb
  obtain ⟨hv, _, _, ht, -⟩ := stringProjection.{u,v} F ψ ν hn A τ hτ
  obtain ⟨h, hS, hs, hδ, hP⟩ := hp
  obtain ⟨P, e, hp, hn', _, ⟨c, hc, _⟩, hR⟩ :=
    ((hi A τ hτ).2 Q hQ).2 δ' σ ⟨h, hS, hs, hδ, he⟩
  have hPQ : P = Q' := eq_of_heq (hp.2.2.2.2.symm.trans hP)
  subst P
  exact BlockIdentity.of_standard.{u,v} (F := F) (ψ := ψ) (ν := ν) (B := B) (S := A.rows)
    (t := A.rowWeights) (δ' := δ') (δ := A.weightBlocks F τ) (σ := σ)
    (Q' := Q') (Q := Q) ht (fun i => (hv i).antitone) (e := e) hn'
    (b := c) (b' := b) hc (hR c hc) (a := a) ha hb

private def leviCast {C D : BlockShape n} (h : C = D) :
    C.Levi F.Carrier ≃ₜ* D.Levi F.Carrier := by
  subst D
  exact ContinuousMulEquiv.refl _

private theorem leviCast_embedding {C D : BlockShape n} (h : C = D) (m : C.Levi F.Carrier) :
    D.leviEmbedding F.Carrier (leviCast F h m) = C.leviEmbedding F.Carrier m := by
  subst D
  rfl

private theorem leviCast_tensor {C D : BlockShape n} (h : C = D)
    {π : Blocks.{u,max u v} 𝕋 C} {π' : Blocks.{u,max u v} 𝕋 D} (hπ : HEq π π')
    {s : Fin C.length → ℂ} {s' : Fin D.length → ℂ} (hs : HEq s s')
    (m : C.Levi F.Carrier) (y : BlockTensor 𝕋 C π) :
    blockTensorCast 𝕋 h hπ ((leviTensor 𝕋 C π s).representation m y) =
      (leviTensor 𝕋 D π' s').representation (leviCast F h m) (blockTensorCast 𝕋 h hπ y) := by
  subst D
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  rfl

private def blockLift (σ : Equiv.Perm (Fin B.length)) (h : permutedShape B σ = B) :
    (blockModel F B).Lift where
  rep := weylRepresentative B σ
  act := (FiniteTensor.reindexGroupContinuous (fun i => GeneralLinear (B.size i) F.Carrier)
    σ.symm).trans (leviCast F h)
  acts m := (leviCast_embedding F h (fun i => m (σ⁻¹ i))).trans
    (weylRepresentative_conj_leviEmbedding B σ m).symm

private def reindexLeviTensor {π' π : Blocks.{u,max u v} 𝕋 B}
    {σ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    (h : permutedShape B σ = B) (hπ : HEq (permutedBlocks σ π) π')
    (hs : HEq (permutedParameter (B := B) σ s) s) :
    Representation.Equiv ((leviTensor 𝕋 B π s).representation.comp
      (blockLift F B σ h).act.symm.toMonoidHom) (leviTensor 𝕋 B π' s).representation := by
  let L := (tensorReindex π σ).trans (blockTensorCast 𝕋 h hπ)
  refine Representation.Equiv.mk L ?_
  intro m
  let a := (blockLift F B σ h).act
  obtain ⟨m, rfl⟩ := a.surjective m
  apply LinearMap.ext
  intro y
  change L ((leviTensor 𝕋 B π s).representation (a.symm (a m)) y) =
    (leviTensor 𝕋 B π' s).representation (a m) (L y)
  rw [a.symm_apply_apply]
  exact (congrArg (blockTensorCast 𝕋 h hπ) (leviTensor_reindex (π := π) (s := s) σ m y)).trans
    (leviCast_tensor F h hπ hs (permutedLeviEquiv B σ m) (tensorReindex π σ y))

private def mapLeviTensor {π' π : Blocks.{u,max u v} 𝕋 B}
    (e : BlockEquivalences 𝕋 B π' π) (s : Fin B.length → ℂ) :
    (leviTensor 𝕋 B π' s).representation.Equiv (leviTensor 𝕋 B π s).representation :=
  Representation.Equiv.mk (PiTensorProduct.congr fun i => (e i).toLinearEquiv) fun m =>
    (FiniteTensor.externalMap (fun i => twistIntertwining
      ((𝕋).determinantComplexPower (B.size i) (s i)) (e i).toIntertwiningMap)).isIntertwining' m

/-- On the standard parabolic the two coordinate formulas give an operator
and force its self-map to be the identity. -/
theorem blockRealization : BlockRealization.{u,v} F ψ ν B := by
  intro π' π σ e s hi
  obtain ⟨⟨R, hR, hu⟩, _⟩ := id hi
  obtain ⟨h, hπ, hs, -⟩ := id hR
  let x := blockLift F B σ h
  let d := reindexLeviTensor F B h hπ hs
  let b := mapLeviTensor F B e s
  let E := (𝕋).normalizedParabolicInducedEquiv B d
  refine ⟨x, rfl, ?_, ?_⟩
  · let op : ParabolicModel.Operator (leviTensor 𝕋 B π s).representation x :=
      { normalized := E.symm.toIntertwiningMap.comp R
        extension := d.trans b }
    refine ⟨op, h, hπ, fun _ => rfl, ?_⟩
    intro R' hR' f g
    rw [hu R' hR']
    exact congrArg (fun z : induced 𝕋 B π' s => inducedEval z g) (E.apply_symm_apply (R f))
  · intro op hop
    have c : Compares.{u,v,u,max u v} op F ψ ν B π' π σ e s := by
      obtain ⟨_, _, he, hn⟩ := hop
      refine ⟨LinearEquiv.refl ℂ _, E.toLinearEquiv, ?_, ?_⟩
      · intro R' hR' f
        apply NormalizedIntertwining.induced_ext 𝕋
        intro g
        exact hn R' hR' f g
      · intro f
        apply NormalizedIntertwining.induced_ext 𝕋
        intro g
        exact he (f.val.val g)
    exact ⟨c, c.selfMap hi⟩

end

/-- Deduce the equal-exponent identity, the row descent and the comparison
on sections from the chamber formula. -/
theorem identity_of_chamber (hc : ChamberCoefficient.{u,v}) : IdentityStatement.{u,v} := by
  have he : EqualExponentStatement.{u,v} :=
    equalExponentReduction.{u,v} jacquetExistence hc equalInversionShift
  refine ⟨he, coTemperedRows, ?_⟩
  intro p _ F ψ ν n hn B
  obtain ⟨h₁, h₂⟩ := stringIdentity.{u,v} he coTemperedRows F ψ ν hn B
  exact ⟨h₁, h₂, blockRealization.{u,v} F ψ ν B⟩

open GenericIntertwining.BlockLine in
/-- The untwisted identity for equal shifts on inversions and for centered
strings, with the normalized operator realized on parabolic sections. -/
theorem identity : IdentityStatement.{u,v} :=
  identity_of_chamber.{u,v} (JacquetSliceStatement.chamberCoefficient.{u,v}
    jacquetSliceStatement.{u,v} jacquetExistence.{u,max u v} GenericIntertwining.twoBlockCoefficient)

end Langlands.Endoscopy.UntwistedGL
