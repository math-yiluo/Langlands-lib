import Langlands.Automorphic.CuspidalSpectralPresentation
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw
import Langlands.Global.FiniteAdelicGL.LocalBlockCompactEvaluation
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Evaluation of finite Levi slices at a finite place -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Global.CuspidalPairEisenstein.Oneplace

open Automorphic AdelicBlockParabolic NumberField FiniteTensor Shahidi PrimitiveAdelicHeight

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : FiniteRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

private def pointEvaluation {n : ℕ} (S : FiniteRealization F n) (x : AdelicGL F n) :
    Module.Dual ℂ S.Space where
  toFun f := ContinuousRationalFunctions.evaluate F n (S.toContinuous f) x
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

private theorem pointEvaluation_separates {n : ℕ} (S : FiniteRealization F n) (f : S.Space)
    (hf : ∀ x, pointEvaluation S x f = 0) : f = 0 := by
  apply S.toContinuous_injective
  rw [map_zero]
  apply ContinuousRationalFunctions.toContinuousMap_injective F n
  ext x
  exact hf x

variable (S : FiniteRealization F (r + 1)) (Sd : FiniteRealization F (t + 1))

private def blockPointEvaluation (i : Fin 2) :
    (AdelicGL F ((blockShape r t).size i)) →
      Module.Dual ℂ (pairCarrier S.Space Sd.Space i) :=
  match i with
  | 0 => pointEvaluation S
  | 1 => pointEvaluation Sd

/-- Evaluate a tensor of finite realizations as a function on the adelic Levi. -/
def finiteSliceEvaluation :
    (⨂[ℂ] i, pairCarrier S.Space Sd.Space i) →ₗ[ℂ] (FullLevi F (blockShape r t) → ℂ) :=
  LinearMap.pi fun M => productFunctional (fun i => blockPointEvaluation S Sd i (M i))

theorem finiteSliceEvaluation_injective : Function.Injective (finiteSliceEvaluation S Sd) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  refine productFunctional_separates (blockPointEvaluation S Sd) ?_ z ?_
  · intro i
    fin_cases i
    · exact pointEvaluation_separates S
    · exact pointEvaluation_separates Sd
  · intro M
    exact congrFun hz M

@[simp] theorem finiteSliceEvaluation_pairTensor (f : S.Space) (g : Sd.Space)
    (M : FullLevi F (blockShape r t)) :
    finiteSliceEvaluation S Sd (pairTensor f g) M =
      ContinuousRationalFunctions.evaluate F (r + 1) (S.toContinuous f) (M (0 : Fin 2)) *
      ContinuousRationalFunctions.evaluate F (t + 1) (Sd.toContinuous g) (M (1 : Fin 2)) := by
  change productFunctional _ (PiTensorProduct.tprod ℂ (pairVector f g)) = _
  rw [productFunctional_tprod, Fin.prod_univ_two]
  rfl

private theorem pairVector_eta {A B : Type w} (f : ∀ i, pairCarrier A B i) :
    pairVector (f 0) (f 1) = f := by
  funext i
  fin_cases i <;> rfl

private theorem pairTensor_ext {A B : Type w} {C : Type w'}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    {L R : (⨂[ℂ] i, pairCarrier A B i) →ₗ[ℂ] C}
    (h : ∀ a b, L (pairTensor a b) = R (pairTensor a b)) : L = R := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change L (PiTensorProduct.tprod ℂ f) = R (PiTensorProduct.tprod ℂ f)
  rw [← pairVector_eta f]
  exact h _ _

/-- The span of products of realized forms on the two blocks. -/
def finiteSliceProductSpan : Submodule ℂ (FullLevi F (blockShape r t) → ℂ) :=
  Submodule.span ℂ (Set.range fun f : S.Space × Sd.Space =>
    fun M : FullLevi F (blockShape r t) =>
      ContinuousRationalFunctions.evaluate F (r + 1) (S.toContinuous f.1) (M (0 : Fin 2)) *
      ContinuousRationalFunctions.evaluate F (t + 1) (Sd.toContinuous f.2) (M (1 : Fin 2)))

/-- The product evaluation realizes exactly the span of products of the two spaces. -/
theorem finiteSliceEvaluation_range :
    LinearMap.range (finiteSliceEvaluation S Sd) = finiteSliceProductSpan S Sd := by
  let E := finiteSliceEvaluation S Sd
  let V := pairCarrier S.Space Sd.Space
  let prod := fun f : S.Space × Sd.Space => fun M : FullLevi F (blockShape r t) =>
    ContinuousRationalFunctions.evaluate F (r + 1) (S.toContinuous f.1) (M (0 : Fin 2)) *
    ContinuousRationalFunctions.evaluate F (t + 1) (Sd.toContinuous f.2) (M (1 : Fin 2))
  have hp (f : ∀ i, V i) : E (PiTensorProduct.tprod ℂ f) = prod (f 0, f 1) := by
    have ht : PiTensorProduct.tprod ℂ f = pairTensor (f 0) (f 1) :=
      congrArg (PiTensorProduct.tprod ℂ) (pairVector_eta f).symm
    exact (congrArg E ht).trans (funext (finiteSliceEvaluation_pairTensor S Sd _ _))
  have hr : Set.range (E ∘ PiTensorProduct.tprod ℂ) = Set.range prod := by
    ext α
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨(f 0, f 1), (hp f).symm⟩
    · rintro ⟨⟨f, g⟩, rfl⟩
      exact ⟨pairVector f g, hp (pairVector f g)⟩
  change LinearMap.range E = Submodule.span ℂ (Set.range prod)
  calc
    LinearMap.range E = Submodule.map E ⊤ := (Submodule.map_top E).symm
    _ = Submodule.map E (Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ :
        MultilinearMap ℂ V (⨂[ℂ] i, V i)))) :=
      congrArg (Submodule.map E) PiTensorProduct.span_tprod_eq_top.symm
    _ = Submodule.span ℂ (E '' Set.range (PiTensorProduct.tprod ℂ)) := Submodule.map_span E _
    _ = Submodule.span ℂ (Set.range prod) := by rw [← Set.range_comp, hr]

/-- Local block action on the tensor of the realized spaces. -/
abbrev finiteSliceAction (v : FinitePlace F) :=
  (twoBlocks (r + 1) (t + 1) (Nat.succ_pos _) (Nat.succ_pos _)).blockTensor
    (pairFamily (S.localRepresentation v) (Sd.localRepresentation v))

/-- Local action of the finite realizations gives right translation on the product functions. -/
theorem finiteSliceEvaluation_action (v : FinitePlace F)
    (l : (twoBlocks (r + 1) (t + 1) (Nat.succ_pos _) (Nat.succ_pos _)).Levi (FiniteCompletion F v))
    (z : ⨂[ℂ] i, pairCarrier S.Space Sd.Space i) (M : FullLevi F (blockShape r t)) :
    finiteSliceEvaluation S Sd (finiteSliceAction S Sd v l z) M =
      finiteSliceEvaluation S Sd z (M * localLevi F r t v (l 0) (l 1)) := by
  let E := finiteSliceEvaluation S Sd
  let L := (LinearMap.proj M : (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp E
  let R := (LinearMap.proj (M * localLevi F r t v (l 0) (l 1)) :
    (FullLevi F (blockShape r t) → ℂ) →ₗ[ℂ] ℂ).comp E
  let A := finiteSliceAction S Sd v l
  change (L.comp A) z = R z
  suffices e : L.comp A = R from LinearMap.congr_fun e z
  apply pairTensor_ext
  intro f g
  change E (finiteSliceAction S Sd v l (pairTensor f g)) M =
    E (pairTensor f g) (M * localLevi F r t v (l 0) (l 1))
  calc
    _ = E (pairTensor (S.localRepresentation v (l 0) f)
        (Sd.localRepresentation v (l 1) g)) M :=
      congrArg (fun w => E w M)
        (blockTensor_pairTensor (Nat.succ_pos r) (Nat.succ_pos t)
          (S.localRepresentation v) (Sd.localRepresentation v) l f g)
    _ = _ := by
      simp only [E, finiteSliceEvaluation_pairTensor]
      rfl

section Geometry

local notation "B" => blockShape r t
local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))

private theorem adelicAt_comp_mem_parabolic {n : ℕ} (C : GeneralLinear.BlockShape n)
    (v : FinitePlace F) (p : Full F C) :
    adelicAt F n v (comp F n v p.val) ∈ C.parabolic (Adeles F) := by
  rw [GeneralLinear.BlockShape.mem_parabolic_iff]
  intro i j a b hji
  apply adelicAt_apply_eq_zero
  · intro he
    exact (ne_of_gt hji) (congrArg Sigma.fst (C.indexEquiv.injective he))
  · have h := (C.mem_parabolic_iff _ _).mp p.property i j a b hji
    rw [comp_eq_map]
    change finiteProjection F v (p.val (C.index i a) (C.index j b)) = 0
    rw [h, map_zero]

/-- In the adelic Iwasawa decomposition, both factors can be taken trivial at a
place where the input matrix is trivial. -/
theorem exists_parabolic_compact_away (v : FinitePlace F) (h : AdelicGL F N)
    (hh : comp F N v h = 1) :
    ∃ (p : Full F B) (k : standardCompact F N),
      comp F N v p.val = 1 ∧ comp F N v k.val = 1 ∧ p.val * k.val = h := by
  obtain ⟨p, k, hk, hpk⟩ := exists_parabolic_factor' F r t h
  let erase (g : AdelicGL F N) := g * (adelicAt F N v (comp F N v g))⁻¹
  have herase (g : AdelicGL F N) : comp F N v (erase g) = 1 := by
    change comp F N v (g * (adelicAt F N v (comp F N v g))⁻¹) = 1
    rw [map_mul, map_inv, comp_adelicAt, mul_inv_cancel]
  have hp' : erase p.val ∈ (B).parabolic (Adeles F) :=
    mul_mem p.property (inv_mem (adelicAt_comp_mem_parabolic B v p))
  have hk' : erase k ∈ standardCompact F N := mul_mem hk (inv_mem
    (adelicAt_mem_standardCompact v (comp_mem_localIntegral_of_mem_standardCompact v hk)))
  refine ⟨⟨erase p.val, hp'⟩, ⟨erase k, hk'⟩, herase _, herase _, ?_⟩
  apply adelic_ext
  · change AdelicGL.infinite F N (erase p.val * erase k) = _
    simpa only [erase, map_mul, map_inv, infinite_adelicAt, inv_one, mul_one] using
      congrArg (AdelicGL.infinite F N) hpk
  · intro w
    change comp F N w (erase p.val * erase k) = _
    by_cases hw : w = v
    · subst w
      rw [map_mul, herase, herase, one_mul, hh]
    · simpa only [erase, map_mul, map_inv, comp_adelicAt_of_ne N hw, inv_one, mul_one] using
        congrArg (comp F N w) hpk

private theorem blockAt_mem_standardCompact (v : FinitePlace F) {k : FiniteLocalGL F Nv v}
    (hk : k ∈ FiniteAdelicGL.localIntegral F Nv v) :
    blockAt F r t v k ∈ standardCompact F N := by
  apply adelicAt_mem_standardCompact
  obtain ⟨h, hi⟩ := (FiniteAdelicGL.mem_localIntegral F Nv v k).mp hk
  apply (FiniteAdelicGL.mem_localIntegral F N v _).mpr
  refine ⟨fun i j => h _ _, fun i j => ?_⟩
  rw [← map_inv]
  exact hi _ _

private theorem blockAt_parabolic (v : FinitePlace F)
    (p : (Bv).parabolic (FiniteCompletion F v)) :
    ∃ u ∈ (B).unipotentSubgroup (Adeles F),
      blockAt F r t v p.val =
        u * (B).leviEmbedding (Adeles F) (localLevi F r t v
          ((Bv).leviProjection (FiniteCompletion F v) p 0)
          ((Bv).leviProjection (FiniteCompletion F v) p 1)) := by
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let m := (Bv).leviInParabolic (FiniteCompletion F v) l
  let u := (Bv).unipotentPart (FiniteCompletion F v) p
  have hp : p = u.val * m := by
    change p = (p * m⁻¹) * m
    rw [inv_mul_cancel_right]
  have hm : m.val = GeneralLinear.blockSum (l 0, l 1) := by
    change (Bv).leviEmbedding _ l = _
    exact twoBlocks_leviEmbedding _ _ _ l
  refine ⟨blockAt F r t v u.val.val, blockAt_mem_unipotentSubgroup v ⟨_, u.property, rfl⟩, ?_⟩
  have he := congrArg Subtype.val hp
  change p.val = u.val.val * m.val at he
  rw [he, blockAt_mul, hm]
  exact congrArg (blockAt F r t v u.val.val * ·)
    (blockAt_blockSum (r := r) (t := t) v (l 0) (l 1))

/-- The unipotent part of a local parabolic matrix disappears from the twisted
section after insertion at a finite place. -/
theorem twisted_levi_blockAt_parabolic [CompactSpace (AdeleQuotient F)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (s : ℂ) (v : FinitePlace F)
    (M : FullLevi F B) (p : (Bv).parabolic (FiniteCompletion F v)) (g : AdelicGL F N) :
    twisted φ s ((B).leviEmbedding (Adeles F) M * (blockAt F r t v p.val * g)) =
      twisted φ s ((B).leviEmbedding (Adeles F) (M * localLevi F r t v
        ((Bv).leviProjection (FiniteCompletion F v) p 0)
        ((Bv).leviProjection (FiniteCompletion F v) p 1)) * g) := by
  obtain ⟨u, hu, hp⟩ := blockAt_parabolic v p
  rw [hp, map_mul]
  let a := (B).leviEmbedding (Adeles F) M
  let b := (B).leviEmbedding (Adeles F) (localLevi F r t v
      ((Bv).leviProjection (FiniteCompletion F v) p 0)
      ((Bv).leviProjection (FiniteCompletion F v) p 1))
  change twisted φ s (a * (u * b * g)) = twisted φ s (a * b * g)
  have he : a * (u * b * g) = (a * u * a⁻¹) * (a * b * g) := by group
  exact (congrArg (twisted φ s) he).trans
    (twisted_unipotent_mul hφ s _ (levi_conj_mem M u hu) _)

end Geometry

section LocalSlice

local notation "B" => blockShape r t
local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))

open AdelicBlockDeterminantCharacter

/-- Each normalized compact Levi slice belongs to the product span of the given realizations. -/
def HasFiniteSliceSpan (φ : AdelicGL F N → ℂ) : Prop :=
  ∀ k : standardCompact F N,
    (fun M : FullLevi F B =>
      ((leviHalfCharacter F B M : ℂˣ) : ℂ)⁻¹ *
        φ ((B).leviEmbedding (Adeles F) M * k.val)) ∈ finiteSliceProductSpan S Sd

variable {S Sd}
private theorem levFactor_ne_zero (s : ℂ) (M : FullLevi F B) : levFactor s M ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Complex.exp_ne_zero _)

variable (S Sd) in
private def RepresentsTwistedSlice (φ : AdelicGL F N → ℂ) (s : ℂ) (g : AdelicGL F N)
    (z : ⨂[ℂ] i, pairCarrier S.Space Sd.Space i) : Prop :=
  ∀ M : FullLevi F B,
    twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M * g) =
      levFactor s M * finiteSliceEvaluation S Sd z M

set_option maxHeartbeats 600000 in
private theorem exists_compactSlice {φ : AdelicGL F N → ℂ} (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (k : standardCompact F N) :
    ∃ z, RepresentsTwistedSlice S Sd φ s k.val z := by
  have hm := hspan k
  rw [← finiteSliceEvaluation_range S Sd] at hm
  obtain ⟨z, hz⟩ := hm
  refine ⟨z, fun M => ?_⟩
  let a := ((leviHalfCharacter F B M : ℂˣ) : ℂ)
  let b := Complex.exp (s / ((N : ℕ) : ℂ) *
    (Real.log ((leviCharacter F B M : NNReal) : ℝ) : ℂ))
  let g := (B).leviEmbedding (Adeles F) M * k.val
  have e : finiteSliceEvaluation S Sd z M = a⁻¹ * φ g := congrFun hz M
  have hb : heightPower F r t s g = b := heightPower_levi_mul s M k.val k.property
  have hscale (a b c : ℂ) (ha : a ≠ 0) : c * b = (a * b) * (a⁻¹ * c) := by
    rw [mul_comm a b, mul_assoc, mul_inv_cancel_left₀ ha, mul_comm b c]
  calc
    _ = φ g * b := congrArg (φ g * ·) hb
    _ = (a * b) * (a⁻¹ * φ g) := hscale a b (φ g) (Units.ne_zero _)
    _ = _ := congrArg ((a * b) * ·) e.symm

set_option maxHeartbeats 600000 in
private theorem finiteSliceEvaluation_weighted_action (s : ℂ) (v : FinitePlace F)
    (l : (Bv).Levi (FiniteCompletion F v))
    (z : ⨂[ℂ] i, pairCarrier S.Space Sd.Space i) (M : FullLevi F B) :
    let q := localLevi F r t v (l 0) (l 1)
    levFactor s (M * q) * finiteSliceEvaluation S Sd z (M * q) =
      levFactor s M * finiteSliceEvaluation S Sd (levFactor s q • finiteSliceAction S Sd v l z) M := by
  let q := localLevi F r t v (l 0) (l 1)
  let c := levFactor s q
  let w := finiteSliceAction S Sd v l z
  let E := finiteSliceEvaluation S Sd
  have e : E (c • w) M = c * E w M := congrFun (E.map_smul c w) M
  calc
    levFactor s (M * q) * E z (M * q) =
        (levFactor s M * c) * E w M :=
      congrArg₂ (· * ·) (levFactor_mul s M q) (finiteSliceEvaluation_action S Sd v l z M).symm
    _ = levFactor s M * (c * E w M) := mul_assoc _ _ _
    _ = levFactor s M * E (c • w) M := congrArg (levFactor s M * ·) e.symm

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}

set_option maxHeartbeats 600000 in
private theorem exists_twistedLocalSlice {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan S Sd φ) (s : ℂ) (v : FinitePlace F)
    (k₀ : standardCompact F N) (y : FiniteLocalGL F Nv v) :
    ∃ z, RepresentsTwistedSlice S Sd φ s (blockAt F r t v y * k₀.val) z := by
  obtain ⟨p, k, hy⟩ := FiniteAdelicGL.exists_local_parabolic_mul_integral F Bv v y
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let q := localLevi F r t v (l 0) (l 1)
  let κ : standardCompact F N := ⟨blockAt F r t v k.val * k₀.val,
    mul_mem (blockAt_mem_standardCompact (r := r) (t := t) v k.property) k₀.property⟩
  obtain ⟨z, hz⟩ := exists_compactSlice hspan s κ
  let w : ⨂[ℂ] i, pairCarrier S.Space Sd.Space i :=
    levFactor s q • finiteSliceAction S Sd v l z
  refine ⟨w, fun M => ?_⟩
  have hey : blockAt F r t v y * k₀.val = blockAt F r t v p.val * κ.val :=
    (congrArg (fun x => blockAt F r t v x * k₀.val) hy).trans
      ((congrArg (· * k₀.val) (blockAt_mul (r := r) (t := t) v p.val k.val)).trans
        (mul_assoc _ _ _))
  calc
    _ = twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M *
        (blockAt F r t v p.val * κ.val)) :=
      congrArg (fun g => twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M * g)) hey
    _ = twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) (M * q) * κ.val) :=
      twisted_levi_blockAt_parabolic hφ s v M p κ.val
    _ = levFactor s (M * q) * finiteSliceEvaluation S Sd z (M * q) := hz (M * q)
    _ = _ := finiteSliceEvaluation_weighted_action s v l z M

/-- The tensor represented by the normalized twisted Levi slice at `ι_v(y) k₀`. -/
def twistedLocalSlice {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ)
    (s : ℂ) (v : FinitePlace F) (k₀ : standardCompact F N) (y : FiniteLocalGL F Nv v) :
    ⨂[ℂ] i, pairCarrier S.Space Sd.Space i :=
  (exists_twistedLocalSlice (φ := φ) (S := S) (Sd := Sd) hφ hspan s v k₀ y).choose

theorem twistedLocalSlice_eval {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ) (s : ℂ) (v : FinitePlace F)
    (k₀ : standardCompact F N)
    (y : FiniteLocalGL F Nv v) (M : FullLevi F B) :
    twisted (r := r) (t := t) φ s
      ((B).leviEmbedding (Adeles F) M * (blockAt F r t v y * k₀.val)) =
      levFactor s M * finiteSliceEvaluation S Sd (twistedLocalSlice hφ hspan s v k₀ y) M :=
  (exists_twistedLocalSlice (φ := φ) (S := S) (Sd := Sd) hφ hspan s v k₀ y).choose_spec M

set_option maxHeartbeats 800000 in
theorem twistedLocalSlice_covariant {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ) (s : ℂ) (v : FinitePlace F)
    (k₀ : standardCompact F N)
    (p : (Bv).parabolic (FiniteCompletion F v))
    (y : FiniteLocalGL F Nv v) :
    twistedLocalSlice hφ hspan s v k₀ (p.val * y) =
      levFactor s (localLevi F r t v ((Bv).leviProjection (FiniteCompletion F v) p 0)
        ((Bv).leviProjection (FiniteCompletion F v) p 1)) •
        finiteSliceAction S Sd v ((Bv).leviProjection (FiniteCompletion F v) p)
          (twistedLocalSlice hφ hspan s v k₀ y) := by
  apply finiteSliceEvaluation_injective S Sd
  funext M
  apply mul_left_cancel₀ (levFactor_ne_zero s M)
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let q := localLevi F r t v (l 0) (l 1)
  change levFactor s M * finiteSliceEvaluation S Sd
      (twistedLocalSlice hφ hspan s v k₀ (p.val * y)) M =
    levFactor s M * finiteSliceEvaluation S Sd
      (levFactor s q • finiteSliceAction S Sd v l (twistedLocalSlice hφ hspan s v k₀ y)) M
  have hey : blockAt F r t v (p.val * y) * k₀.val =
      blockAt F r t v p.val * (blockAt F r t v y * k₀.val) :=
    (congrArg (· * k₀.val) (blockAt_mul (r := r) (t := t) v p.val y)).trans (mul_assoc _ _ _)
  calc
    _ = twisted (r := r) (t := t) φ s
        ((B).leviEmbedding (Adeles F) M * (blockAt F r t v (p.val * y) * k₀.val)) :=
      (twistedLocalSlice_eval hφ hspan s v k₀ (p.val * y) M).symm
    _ = twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M *
        (blockAt F r t v p.val * (blockAt F r t v y * k₀.val))) :=
      congrArg (fun g => twisted (r := r) (t := t) φ s ((B).leviEmbedding (Adeles F) M * g)) hey
    _ = twisted (r := r) (t := t) φ s
        ((B).leviEmbedding (Adeles F) (M * q) * (blockAt F r t v y * k₀.val)) :=
      twisted_levi_blockAt_parabolic hφ s v M p _
    _ = levFactor s (M * q) * finiteSliceEvaluation S Sd
        (twistedLocalSlice hφ hspan s v k₀ y) (M * q) :=
      twistedLocalSlice_eval hφ hspan s v k₀ y (M * q)
    _ = _ := finiteSliceEvaluation_weighted_action s v l (twistedLocalSlice hφ hspan s v k₀ y) M

set_option maxHeartbeats 600000 in
/-- The finite adelic stabilizer of the section gives a uniform local stabilizer. -/
theorem twistedLocalSlice_right_invariant {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan S Sd φ) (s : ℂ) (v : FinitePlace F)
    (k₀ : standardCompact F N)
    (hk₀ : comp F N v k₀.val = 1) :
    ∃ J : OpenSubgroup (FiniteLocalGL F Nv v),
      (∀ j ∈ J, j ∈ FiniteAdelicGL.localIntegral F Nv v) ∧
      ∀ (j : J) (y : FiniteLocalGL F Nv v),
        twistedLocalSlice hφ hspan s v k₀ (y * j.val) =
          twistedLocalSlice hφ hspan s v k₀ y := by
  obtain ⟨J₀, hJ₀⟩ := hφ.2.1
  let e := GeneralLinear.reindex (R := FiniteCompletion F v) (blockEquiv r t)
  let ιf := (FiniteAdelicGL.localInclusion F N v).toMonoidHom.comp e.toMonoidHom
  have hιf : Continuous ιf := (FiniteAdelicGL.localInclusion F N v).continuous.comp
    (GeneralLinear.reindexContinuous (R := FiniteCompletion F v) (blockEquiv r t)).continuous
  let J : OpenSubgroup (FiniteLocalGL F Nv v) :=
    J₀.comap ιf hιf ⊓ FiniteAdelicGL.localIntegral F Nv v
  refine ⟨J, fun j hj => hj.2, fun j y => ?_⟩
  have hj : ιf j.val ∈ J₀ := j.property.1
  have hj' : j.val ∈ FiniteAdelicGL.localIntegral F Nv v := j.property.2
  have hij := blockAt_mem_standardCompact (r := r) (t := t) v hj'
  have hinv (g : AdelicGL F N) :
      twisted (r := r) (t := t) φ s (g * blockAt F r t v j.val) =
        twisted (r := r) (t := t) φ s g :=
    congrArg₂ (· * ·) (hJ₀ (⟨ιf j.val, hj⟩ : J₀) g)
      (heightPower_mul_compact (r := r) (t := t) s g (blockAt F r t v j.val) hij)
  let a := blockAt F r t v y
  let b := blockAt F r t v j.val
  have hcomm : b * k₀.val = k₀.val * b := (commute_adelicAt v hk₀ (e j.val)).eq.symm
  have he : blockAt F r t v (y * j.val) * k₀.val = (a * k₀.val) * b := calc
    _ = (a * b) * k₀.val := congrArg (· * k₀.val) (blockAt_mul (r := r) (t := t) v y j.val)
    _ = a * (b * k₀.val) := mul_assoc _ _ _
    _ = a * (k₀.val * b) := congrArg (a * ·) hcomm
    _ = _ := (mul_assoc _ _ _).symm
  apply finiteSliceEvaluation_injective S Sd
  funext M
  apply mul_left_cancel₀ (levFactor_ne_zero s M)
  let m := (B).leviEmbedding (Adeles F) M
  have harg : m * (blockAt F r t v (y * j.val) * k₀.val) = (m * (a * k₀.val)) * b :=
    (congrArg (m * ·) he).trans (mul_assoc _ _ _).symm
  calc
    _ = twisted (r := r) (t := t) φ s (m * (blockAt F r t v (y * j.val) * k₀.val)) :=
      (twistedLocalSlice_eval hφ hspan s v k₀ (y * j.val) M).symm
    _ = twisted (r := r) (t := t) φ s ((m * (a * k₀.val)) * b) :=
      congrArg (twisted (r := r) (t := t) φ s) harg
    _ = twisted (r := r) (t := t) φ s (m * (a * k₀.val)) := hinv _
    _ = _ := twistedLocalSlice_eval hφ hspan s v k₀ y M

omit [CompactSpace (AdeleQuotient F)] in
/-- A function with a uniform open right stabilizer takes finitely many values on
the integral subgroup. -/
theorem finite_range_on_localIntegral {A : Type w} (v : FinitePlace F)
    (u : FiniteLocalGL F Nv v → A) (J : OpenSubgroup (FiniteLocalGL F Nv v))
    (hJ : ∀ (j : J) y, u (y * j.val) = u y) :
    (Set.range fun k : FiniteAdelicGL.localIntegral F Nv v => u k.val).Finite := by
  have h : IsLocallyConstant u := (IsLocallyConstant.iff_exists_open u).2 fun y => by
    refine ⟨(fun x => y⁻¹ * x) ⁻¹' (J : Set (FiniteLocalGL F Nv v)),
      J.isOpen.preimage (continuous_const.mul continuous_id), ?_, fun x hx => ?_⟩
    · change y⁻¹ * y ∈ J
      rw [inv_mul_cancel]
      exact J.one_mem
    · simpa only [mul_inv_cancel_left] using hJ ⟨y⁻¹ * x, hx⟩ y
  let : CompactSpace (FiniteAdelicGL.localIntegral F Nv v) :=
    isCompact_iff_compactSpace.mp (FiniteAdelicGL.isCompact_localIntegral F Nv v)
  exact (h.comp_continuous continuous_subtype_val).range_finite

end LocalSlice

end Langlands.Global.CuspidalPairEisenstein.Oneplace
