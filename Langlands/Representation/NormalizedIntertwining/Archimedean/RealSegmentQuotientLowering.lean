import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalLowering
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCovariantLayer

/-! # Central annihilation above the minimum translation weight -/

set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open VoganThetaParabolic
open private layerFactorProjectedCharacter from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationLayerLowering
open private weight_antitone from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentExtremalLowering
open private height_maximum_strict from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationHighestLayer

section Layer
variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
  (B : BlockShape n) (r : ℤ)
  (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)

local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "J" => {v : TranslationTensorIndex n p m // realSegmentTranslationHeight e v = (r : ℝ)}

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "H" => realSegmentTranslationHeightAtLeast (p := p) (m := m) e
variable (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)
  (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
/-- Exclusion of the weakly increasing weights of one layer gives a
central lowering from that height to the next one. -/
def RealSegmentCovariantLayerStatement : Prop :=
  (∀ i, e (σ i) = -e i) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  (∀ v : J, (∀ a, Monotone fun j => translationIndexWeight v.val (B.index a j)) →
    χ ≠ realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v.val)) →
  CovariantLowers Q π χ (H (r : ℝ)) (H ((r : ℝ) + 1))

set_option maxHeartbeats 1600000 in
theorem realSegmentCovariantLayer :
    RealSegmentCovariantLayerStatement (p := p) (m := m) e σ hσ Q hQ B r α c χ := by
  intro he hProjection hGrade hUpper hα hsep
  let q := (realSegmentTranslationNextHeight (p := p) (m := m) e r).mkQ
  let proj := blockRealCenterProjection σ hσ B e Q hQ hProjection hGrade
  let layer := realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection r
  let act := translationScalarTwist (layer.lieAction.comp Q.leviToLie) α
  apply thetaParabolicCovariantLayer Q π χ proj _ _ act q _ _ _
  · intro U Y _ _ _ _ ξ f ψ hs hf hψ
    obtain ⟨v, hmono, hchar⟩ := layerFactorProjectedCharacter e σ hσ he Q hQ hProjection B r hGrade
      α c hUpper hα U Y ξ f ψ hs hf hψ
    rw [hchar]
    exact hsep v hmono
  · exact fun z => (blockRealCenterProjection_eq σ hσ B e Q hQ hProjection hGrade hUpper z).1
  · intro X x
    have hx := (realSegmentTranslationFiltration (p := p) (m := m) σ hσ e he Q hQ hProjection
      (r : ℝ)).1.2 X x.val x.property
    let y : H (r : ℝ) := ⟨_, hx⟩
    let a := α (Q.projection X)
    have heq : π X x.val = (y + a • x).val := rfl
    have hδ : Q.projection (X - Q.leviToLie (Q.projection X)) = 0 := by
      rw [map_sub, show Q.projection (Q.leviToLie (Q.projection X)) = Q.projection X from
        Q.projectionOnLevi _, sub_self]
    have hzero := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).1
      _ hδ (q x)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hzero
    refine ⟨heq.symm ▸ (y + a • x).property, ?_⟩
    rw [show (⟨_, _⟩ : H (r : ℝ)) = y + a • x from Subtype.ext heq, map_add, map_smul]
    exact congrArg (· + a • q x) hzero
  · intro x hx
    change x ∈ realSegmentTranslationNextHeight (p := p) (m := m) e r
    exact (Submodule.Quotient.mk_eq_zero _).mp hx

end Layer
variable {n p m r s k : ℕ} (B : BlockShape n)
  (E : RealSegmentStringIndex r s ≃ (Fin n ⊕ Fin k))
variable (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (α : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ) (c : Fin B.length → ℂ)

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "H" => realSegmentTranslationHeightAtLeast (p := p) (m := m) e
local notation "π" => translationScalarTwist (ModuleRep.lieAction F) (α.comp Q.projection)
local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ
local notation "χ" => (fun v : TranslationTensorIndex n p m =>
  realPairedNormalizedCharacter σ hσ (realSegmentTranslationParameter B c v))

theorem realSegmentAboveHeightLowering
    (he : ∀ i, e (σ i) = -e i)
    (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
    (hGrade : ∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j)
    (hUpper : ∀ i j, blockIndex B i < blockIndex B j → e j < e i)
    (hα : ∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i))
    (v₀ : TranslationTensorIndex n p m)
    (hsep : ∀ v : TranslationTensorIndex n p m,
      (∀ a, Monotone fun j => translationIndexWeight v (B.index a j)) → χ v = χ v₀ →
      realSegmentTranslationHeight e v = realSegmentTranslationHeight e v₀) :
    CovariantLowers Q π (χ v₀) (H (realSegmentTranslationHeight e v₀ + 1)) ⊥ := by
  classical
  let ht (v : TranslationTensorIndex n p m) : ℤ :=
    ∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i)
  have heq (v) : realSegmentTranslationHeight e v = (ht v : ℝ) :=
    realSegmentTranslationHeight_intCast e v
  have lower (i : ℕ) : CovariantLowers Q π (χ v₀)
      (H ((ht v₀ : ℝ) + 1)) (H ((ht v₀ : ℝ) + 1 + i)) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact CovariantLowers.refl _ _ _ _
    | succ i ih =>
      refine CovariantLowers.trans ih ?_
      let a := ht v₀ + 1 + (i : ℤ)
      have ha : (a : ℝ) = (ht v₀ : ℝ) + 1 + i := by simp [a]
      rw [Nat.cast_succ,← add_assoc,← ha]
      apply realSegmentCovariantLayer e σ hσ Q hQ B a α c (χ v₀) he hProjection hGrade hUpper hα
      intro v hv he'
      have h := (hsep v.val hv he'.symm).symm.trans v.property
      rw [heq, ha] at h
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ ht ⟨v₀, Finset.mem_univ _⟩
  let i := (ht v - ht v₀).toNat
  have hi : (i : ℤ) = ht v - ht v₀ := Int.toNat_of_nonneg (sub_nonneg.mpr (hmax v₀ (Finset.mem_univ _)))
  have hbot : H ((ht v₀ : ℝ) + 1 + i) = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    funext y
    apply hx y
    rw [heq]
    exact_mod_cast (show ht y < ht v₀ + 1 + (i : ℤ) by
      have := hmax y (Finset.mem_univ _)
      omega)
  rw [heq v₀]
  simpa only [hbot] using lower i

/-- The kernel of the minimum coordinate consists of coordinates supported
at least one integer step above that minimum. -/
theorem realSegmentLowestKernel (S T : TranslationSubset n p)
    (hS : ∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j)
    (hT : ∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i) :
    LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : TranslationTensorIndex n p m => ℂ)
      (fun _ => (S,T))) = H (realSegmentTranslationHeight e (fun _ : Fin m => (S,T)) + 1) := by
  let w := fun _ : Fin m => (S,T)
  have hneg (v : TranslationTensorIndex n p m) :
      realSegmentTranslationHeight (-e) v = -realSegmentTranslationHeight e v := by
    rw [realSegmentTranslationHeight_sum, realSegmentTranslationHeight_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib, neg_sub_neg, neg_sub]
  ext x
  change x w = 0 ↔ ∀ v, realSegmentTranslationHeight e v < realSegmentTranslationHeight e w + 1 → x v = 0
  constructor
  · intro hx v hv
    by_cases h : v = w
    · exact h.symm ▸ hx
    have hlt := height_maximum_strict (-e) S T (fun i hi j hj => neg_lt_neg (hS i hi j hj))
      (fun i hi j hj => neg_lt_neg (hT i hi j hj)) v h
    change realSegmentTranslationHeight (-e) v < realSegmentTranslationHeight (-e) w at hlt
    rw [hneg,hneg,neg_lt_neg_iff,realSegmentTranslationHeight_intCast,
      realSegmentTranslationHeight_intCast,Int.cast_lt] at hlt
    rw [realSegmentTranslationHeight_intCast,realSegmentTranslationHeight_intCast] at hv
    norm_cast at hv
    omega
  · intro hx
    exact hx w (by linarith)

local notation "I" => RealSegmentStringIndex r s
local notation "P" => @Sum.inl (Fin r) (Fin s ⊕ Fin s ⊕ Fin r)
local notation "U" => (fun j : Fin s => (Sum.inr (Sum.inl j) : I))
local notation "V" => (fun j : Fin s => (Sum.inr (Sum.inr (Sum.inl j)) : I))

variable (S T : TranslationSubset n p) (pad : Fin k → ℝ) (b b' t u a' : ℝ)
local notation "v₀" => (fun _ : Fin m => (S, T))

/-- Four-string exclusion annihilates the kernel of the minimum coordinate by central translation. -/
def RealSegmentQuotientLoweringStatement : Prop :=
  (∀ i, e (σ i) = -e i) →
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val)) →
  (∀ i j, e i = e j ↔ blockIndex B i = blockIndex B j) →
  (∀ i j, blockIndex B i < blockIndex B j → e j < e i) →
  (∀ i, α (Q.projection (d (Pi.single i 1))) = c (blockIndex B i)) →
  (∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j) → (∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i) →
  0 < r → 0 < s → 0 ≤ u → u ≤ t → |b - b'| ≤ t - u → (a' = 0 ∨ a' = m) →
  (m : ℝ) * p ≤ r * (m : ℝ) + s * a' →
  realSegmentStringBase B c E pad = realSegmentFourStrings r s (b+t+m) (b'+u+a') (b'-u-a') (b-t-m) →
  realSegmentStringWeight E v₀ = realSegmentFourCorrections r s m a' →
  StringReversesBlock B E P → StringReversesBlock B E U → StringReversesBlock B E V →
  CovariantLowers Q π (χ v₀) (LinearMap.ker (LinearMap.proj v₀)) ⊥

theorem realSegmentQuotientLowering :
    RealSegmentQuotientLoweringStatement (m := m) B E e σ hσ Q hQ α c S T pad b b' t u a' := by
  intro he hProjection hGrade hUpper hα hS hT hr hs hu hut hb ha' hbudget hbase h₀ hP hU hV
  rw [realSegmentLowestKernel e S T hS hT]
  apply realSegmentAboveHeightLowering B e σ hσ Q hQ α c he hProjection hGrade hUpper hα v₀
  intro v hv hχ
  exact (realSegmentTranslationLayerExclusion B c σ hσ E pad v v₀ b b' t u a' hr hs hu hut hb ha'
    hbudget hbase h₀ (weight_antitone B E hP v hv) (weight_antitone B E hU v hv)
    (weight_antitone B E hV v hv) hχ).2 e

#check RealSegmentQuotientLoweringStatement

end Langlands.NormalizedIntertwining.Archimedean
