import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.RankinSelberg.GenericModel
import Langlands.Representation.RankinSelberg.WhittakerTypeTwist
import Langlands.Representation.RankinSelberg.TwoBlockJacquetConvergenceStatement
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.NormalizedIntertwining.CocycleCompactWhittaker
import Langlands.Representation.Whittaker.EntrywiseCharacter
import Langlands.Representation.NormalizedIntertwining.TemperedLeviCoefficientBound

/-! # Whittaker multiplicity one for generic tempered block induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker Jacquet.Localization

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

variable {N : ℕ} (B : BlockShape N)

/-- An element of the block-`i` upper unipotent group, placed in block `i` of the product
Levi unipotent group. -/
def leviUnipotentSingle (i : Fin B.length) (u : upperUnipotent (B.size i) F.Carrier) :
    leviUpperUnipotent (F := F.Carrier) B :=
  ⟨Pi.mulSingle i u.val, fun j _ => by
    rcases eq_or_ne j i with rfl | h
    · simp
    · rw [Pi.mulSingle_eq_of_ne h]
      exact (upperUnipotent _ _).one_mem⟩

theorem leviWhittakerCharacter_single (ψ : UnitaryAdditiveCharacter F.Carrier)
    (i : Fin B.length) (u : upperUnipotent (B.size i) F.Carrier) :
    leviWhittakerCharacter B ψ.complex (leviUnipotentSingle F B i u) =
      entrywiseCharacter ψ.complex (B.size i) u := by
  rw [leviWhittakerCharacter_apply, Finset.prod_eq_single i]
  · congr 1
    apply Subtype.ext
    simp [leviUpperUnipotentCoordinate, leviUnipotentSingle]
  · intro j _ hj
    have h1 : leviUpperUnipotentCoordinate (F := F.Carrier) B j (leviUnipotentSingle F B i u) = 1 :=
      Subtype.ext (by simp [leviUpperUnipotentCoordinate, leviUnipotentSingle,
        Pi.mulSingle_eq_of_ne hj])
    rw [h1, map_one]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable (π : Blocks.{u, v} F.canonicalTopologicalData B) (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- A nonzero Whittaker functional on the block tensor at parameter `0` gives a nonzero
Whittaker functional on each block. -/
theorem hasFunctional_block (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (hω0 : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) (i : Fin B.length) :
    HasFunctional (N := upperUnipotent (B.size i) F.Carrier)
      (θ := entrywiseCharacter ψ.complex (B.size i)) (π i).representation := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : ∀ j, (π j : Type v), ω (PiTensorProduct.tprod ℂ v) ≠ 0 := by
    by_contra h
    push Not at h
    apply hω0
    apply PiTensorProduct.ext
    ext v
    simpa using h v
  let ℓ : Module.Dual ℂ (π i) :=
    (ω.compMultilinearMap (PiTensorProduct.tprod ℂ)).toLinearMap v i
  have hℓ (x : π i) : ℓ x = ω (PiTensorProduct.tprod ℂ (Function.update v i x)) := rfl
  have hact (u : upperUnipotent (B.size i) F.Carrier) (x : π i) :
      (leviTensor F.canonicalTopologicalData B π 0).representation
          ((leviUnipotentSingle F B i u : leviUpperUnipotent (F := F.Carrier) B) : B.Levi F.Carrier)
          (PiTensorProduct.tprod ℂ (Function.update v i x)) =
        PiTensorProduct.tprod ℂ (Function.update v i ((π i).representation u x)) := by
    have hc : ∀ j, (twistedBlocks F.canonicalTopologicalData B π 0 j).representation
        ((Pi.mulSingle i u.val : B.Levi F.Carrier) j) (Function.update v i x j) =
          Function.update v i ((π i).representation u x) j := by
      intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self, Pi.mulSingle_eq_same]
        exact DFunLike.congr_fun (DFunLike.congr_fun
          (TemperedStrict.twistedBlocks_zero_representation (F := F) (π := π) (i := j)) u.val) x
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one]
        rfl
    change B.blockTensor (fun j => (twistedBlocks F.canonicalTopologicalData B π 0 j).representation)
      (Pi.mulSingle i u.val) _ = _
    rw [BlockShape.blockTensor_tprod]
    congr 1
    exact funext hc
  refine ⟨⟨ℓ, fun u x => ?_⟩, ?_⟩
  · calc ℓ ((π i).representation u x)
        = ω (PiTensorProduct.tprod ℂ (Function.update v i ((π i).representation u x))) := rfl
      _ = ω ((leviTensor F.canonicalTopologicalData B π 0).representation
          ((leviUnipotentSingle F B i u : leviUpperUnipotent (F := F.Carrier) B) : B.Levi F.Carrier)
          (PiTensorProduct.tprod ℂ (Function.update v i x))) := by rw [hact]
      _ = (leviWhittakerCharacter B ψ.complex (leviUnipotentSingle F B i u) : ℂ) *
          ω (PiTensorProduct.tprod ℂ (Function.update v i x)) :=
        hω (leviUnipotentSingle F B i u) _
      _ = _ := by rw [leviWhittakerCharacter_single]; rfl
  · intro h0
    apply hv
    have h := LinearMap.congr_fun h0 (v i)
    rw [hℓ, Function.update_eq_self] at h
    exact h

/-- The normalized induction `induced F.canonicalTopologicalData D A s`, for irreducible
admissible blocks with nonzero Whittaker functionals, is of Whittaker type at every
parameter `s`. -/
theorem isOfWhittakerType_induced (t : ℕ) (D : BlockShape (t + 1))
    (A : Blocks.{u, v} F.canonicalTopologicalData D)
    (hA : ∀ i, (A i).representation.IsIrreducible ∧ IsAdmissible (A i).representation ∧
      HasFunctional (N := upperUnipotent (D.size i) F.Carrier)
        (θ := entrywiseCharacter ψ.complex (D.size i)) (A i).representation)
    (s : Fin D.length → ℂ) :
    RankinSelberg.IsOfWhittakerType t (standardCharacter ψ t)
      (induced F.canonicalTopologicalData D A s).representation := by
  cases D with
  | mk k size hpos hsum =>
    dsimp only at A hA s ⊢
    obtain ⟨d, rfl⟩ : ∃ d : Fin k → ℕ, size = fun i => d i + 1 :=
      ⟨fun i => size i - 1, funext fun i => by have := hpos i; dsimp only; omega⟩
    refine RankinSelberg.normalizedProductWhittakerType p F ψ t k d hsum
      (fun i => (twistedBlocks F.canonicalTopologicalData _ A s i).representation) fun i => ?_
    obtain ⟨hirr, hadm, hf⟩ := hA i
    have hf' : HasFunctional (N := upperUnipotent (d i + 1) F.Carrier)
        (θ := standardCharacter ψ (d i)) (A i).representation := by
      rw [← entrywiseCharacter_eq_standardCharacter]
      exact hf
    exact (RankinSelberg.isOfWhittakerType_twist_iff _ _ (A i).representation
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (d i + 1) (s i))
      (RankinSelberg.determinantComplexPower_upperUnipotent F (d i + 1) (s i))).mpr
      (RankinSelberg.isOfWhittakerType_of_isGeneric F ⟨hirr, hadm, hf'⟩)

/-- Whittaker multiplicity one for the normalized induction of generic tempered blocks, at
every parameter, in positive rank. -/
theorem nonempty_functionals_equiv {t : ℕ} (B : BlockShape (t + 1))
    (π : Blocks.{u, v} F.canonicalTopologicalData B)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) (hω0 : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) (s : Fin B.length → ℂ) :
    Nonempty (functionals (upperUnipotent (t + 1) F.Carrier) (entrywiseCharacter ψ.complex (t + 1))
      (induced F.canonicalTopologicalData B π s).representation ≃ₗ[ℂ] ℂ) := by
  rw [entrywiseCharacter_eq_standardCharacter]
  exact (isOfWhittakerType_induced F ψ t B π
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible, hasFunctional_block F B π ψ ω hω0 hω i⟩) s).2.2

/-- In rank zero a section of the induced representation is determined by its value at `1`. -/
theorem eq_zero_of_inducedEval_one {B : BlockShape 0}
    {π : Blocks.{u, v} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    (f : induced F.canonicalTopologicalData B π s) (h : inducedEval f 1 = 0) : f = 0 := by
  have hg : ∀ g : GeneralLinear 0 F.Carrier, g = 1 := fun g =>
    Units.ext (Matrix.ext fun i => Fin.elim0 i)
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [hg g]
  exact h

/-- A nonzero Whittaker functional on the normalized induction of generic tempered blocks
vanishes only on the span of the relations `u · f - χ(u) f`. -/
theorem ker_le_relations
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) (hω0 : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) (s : Fin B.length → ℂ)
    (L : functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      (induced F.canonicalTopologicalData B π s).representation) (hL : L.val ≠ 0) :
    LinearMap.ker L.val ≤ relations (induced F.canonicalTopologicalData B π s).representation
      (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N) := by
  rcases N with _ | t
  · intro v hv
    have : IsEmpty (Fin B.length) := ⟨fun i => by have := i.isLt; have := B.length_le; omega⟩
    let e : BlockTensor F.canonicalTopologicalData B π ≃ₗ[ℂ] ℂ :=
      PiTensorProduct.isEmptyEquiv (Fin B.length)
    obtain ⟨w, hw⟩ : ∃ w, L.val w ≠ 0 := by
      by_contra h
      push Not at h
      exact hL (LinearMap.ext h)
    have hb : e (inducedEval w 1) ≠ 0 := by
      intro hb
      apply hw
      rw [eq_zero_of_inducedEval_one F w (e.injective (hb.trans e.map_zero.symm)), map_zero]
    have hlin (c : ℂ) : inducedEval (v - c • w) 1 = inducedEval v 1 - c • inducedEval w 1 := rfl
    set a := e (inducedEval v 1) with ha_def
    set b := e (inducedEval w 1) with hb_def
    have h0 : v - (a / b) • w = 0 := by
      apply eq_zero_of_inducedEval_one F
      apply e.injective
      rw [hlin, map_sub, map_smul, map_zero, ← ha_def, ← hb_def, smul_eq_mul,
        div_mul_cancel₀ _ hb, sub_self]
    have hv' : L.val v = (a / b) * L.val w := by
      rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub, h0, map_zero]
    have hv0 : L.val v = 0 := hv
    rw [hv'] at hv0
    have ha : a = 0 := by
      rcases mul_eq_zero.mp hv0 with h | h
      · exact (div_eq_zero_iff.mp h).resolve_right hb
      · exact absurd h hw
    rw [eq_zero_of_inducedEval_one F v (e.injective (ha.trans e.map_zero.symm))]
    exact Submodule.zero_mem _
  · obtain ⟨E⟩ := nonempty_functionals_equiv F ψ B π hπ ω hω0 hω s
    exact functionalKernel_le_relations _ E L hL

end Langlands.Endoscopy.GenericIntertwining.BlockModels
