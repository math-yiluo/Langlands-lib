import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalSupportedCoefficient
import Langlands.Representation.RealReductive.KTypeDifferential
/-! # The diagonal image from two exterior count bounds -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p q : Fin B.length) (u : TranslationFrame N) (d m : ℕ)
  (v : TranslationFrame (B.size p))
  (w : TranslationFrame (B.size q)) (l : List ℂ)
  (σ : Equiv.Perm (Fin (B.size p))) (hσ : Function.Involutive σ) (a : Fin (B.size p) → ℂ)
  (τ : Equiv.Perm (Fin (B.size q))) (hτ : Function.Involutive τ) (b : Fin (B.size q) → ℂ)
local notation "E" => v.pair d m
local notation "H" => w.pair 0 m
local notation "F" => u.pair d m
local notation "G" => realDiagonalTensorAction π s F p q
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))
local notation "χ" => realPairedNormalizedCharacter σ hσ a
local notation "ψ" => realPairedNormalizedCharacter τ hτ b
local instance countImageGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] (F).Space) :=
  tensorGroup π F p q

private theorem supported_inclusion (hne : p ≠ q) :
  ∃ (k : (E).Space ⊗[ℂ] (H).Space →ₗ[ℂ] (F).Space), Function.Injective k ∧
    (∀ y, (F).lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) ∧
    (∀ (g : leviCompact ℝ B) y, k (TensorProduct.map
      ((E).groupAction (realCompactMap _ (realCompactBlock g p)))
      ((H).groupAction (realCompactMap _ (realCompactBlock g q))) y) =
        (F).groupAction (realCompactLeviMap B g) (k y)) ∧
    (∀ (r : Matrix (Fin N) (Fin N) ℝ) y,
      k (leviTensorSum ((E).lieAction (realBlockDirection (diagBlock B r p)))
        ((H).lieAction (realBlockDirection (diagBlock B r q))) y) =
          (F).lieAction (realBlockDirection (realDiagonalPart B r)) (k y)) ∧
    ∀ x : TranslationTensorIndex N d m, RealDiagonalSupported B p (Prod.fst ∘ x) →
      RealDiagonalSupported B p (Prod.snd ∘ x) → realDiagonalBasis u d m x ∈ LinearMap.range k := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨k,hk,hd,hK,hD,hs⟩ := realDiagonalSupportedCoefficient u v w d 0 m h
    exact ⟨k,hk,hd,hK,hD,fun x h₁ h₂ => hs x (.inl ⟨rfl,h₁,h₂⟩)⟩
  · have he (n : ℕ) (hn : 0 + d = n) :
      ∃ (k : (H).Space ⊗[ℂ] (E).Space →ₗ[ℂ] (u.pair n m).Space), Function.Injective k ∧
        (∀ y, (u.pair n m).lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) ∧
        (∀ (g : leviCompact ℝ B) y, k (TensorProduct.map
          ((H).groupAction (realCompactMap _ (realCompactBlock g q)))
          ((E).groupAction (realCompactMap _ (realCompactBlock g p))) y) =
            (u.pair n m).groupAction (realCompactLeviMap B g) (k y)) ∧
        (∀ (r : Matrix (Fin N) (Fin N) ℝ) y,
          k (leviTensorSum ((H).lieAction (realBlockDirection (diagBlock B r q)))
            ((E).lieAction (realBlockDirection (diagBlock B r p))) y) =
              (u.pair n m).lieAction (realBlockDirection (realDiagonalPart B r)) (k y)) ∧
        ∀ x : TranslationTensorIndex N n m, RealDiagonalSupported B p (Prod.fst ∘ x) →
          RealDiagonalSupported B p (Prod.snd ∘ x) → realDiagonalBasis u n m x ∈ LinearMap.range k := by
        subst n
        obtain ⟨k,hk,hd,hK,hD,hs⟩ := realDiagonalSupportedCoefficient u w v 0 d m h
        exact ⟨k,hk,hd,hK,hD,fun x h₁ h₂ => hs x (.inr ⟨rfl,h₁,h₂⟩)⟩
    obtain ⟨k,hk,hd,hK,hD,hs⟩ := he d (Nat.zero_add _)
    let e := TensorProduct.comm ℂ (E).Space (H).Space
    refine ⟨k.comp e.toLinearMap, hk.comp e.injective, fun y => hd _, ?_, ?_, ?_⟩
    · intro g y
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul y z =>
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,e,TensorProduct.comm_tmul,
          TensorProduct.map_tmul,← hK]
    · intro r y
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul y z =>
        simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,e,TensorProduct.comm_tmul,
          ← hD,leviTensorSum_tmul,map_add]
        exact add_comm _ _
    · intro x h₁ h₂
      obtain ⟨y,hy⟩ := hs x h₁ h₂
      exact ⟨e.symm y,by simpa using hy⟩

variable (r : ℕ) (c c' t t' : ℝ) (pad : Multiset ℝ)
local notation "U" => realDiagonalPiece p q π u d m

/-- The two block count bounds and the central projection on the translated block
suffice for the diagonal image in either order. -/
def RealDiagonalCountImageStatement : Prop :=
  p ≠ q → (∀ i, i = p ∨ i = q) → π q = J q →
  (l : Multiset ℂ) = realDiagonalShiftedSupport a (s p) + realDiagonalShiftedSupport b (s q) →
  RealSegmentCentralProjection χ (realBlockPairModule (J p))
    ((realBlockPairModule (π p)).tensorProduct (E) (fun _ _ h => (show (glReal _).IsPairTangent _ _ from h).1)) →
  (∀ z v, lift ℂ (realBlockPairModule (π q)).lieAction z.val v = ψ z • v) →
  0 < d → 0 < r → 0 ≤ t' → t' ≤ t → |c-c'| ≤ t-t' →
  (l : Multiset ℂ).map Complex.re + pad = realDiagonalStrings d c t + realDiagonalStrings r c' t' →
  RealDiagonalCountBound B s p G U d m c (t+m)
    (fun x => realDiagonalEntries B p (Prod.fst ∘ x)) (fun x => realDiagonalEntries B p (Prod.snd ∘ x)) 0 →
  RealDiagonalCountBound B s q G U r m c' t'
    (fun x => realDiagonalEntries B q (Prod.fst ∘ x)) (fun x => realDiagonalEntries B q (Prod.snd ∘ x)) pad →
  RealExteriorDiagonalImage π J s d m l

theorem realDiagonalCountImage :
    RealDiagonalCountImageStatement π J s p q u d m v l σ hσ a τ hτ b r c c' t t' pad := by
  classical
  intro hne hall he hl hp hq hd hr ht' ht hc hs hP hQ
  let w : TranslationFrame (B.size q) := ⟨τ,hτ⟩
  obtain ⟨k,hk,hzero,hK,hD,hbasis⟩ := supported_inclusion p q u d m v w hne
  refine realDiagonalOneBlockImage π J s p q u d m E w l σ hσ a τ hτ b hne hall he hl hp hq
    k hk hzero hK hD ?_
  intro μ hμ
  let f := realDiagonalAttach k (π p).KFinite (π q).KFinite
  obtain ⟨hspan,hsupp⟩ := realDiagonalCountPieces p q π u d m hall
  refine realDiagonalCountProjection B s p q G U (LinearMap.range f) d r m c c' t t'
    _ _ _ _ pad hne hall hd hr ht' ht hc (fun x => realDiagonalEntries_add B p q hne hall (Prod.fst ∘ x))
    (fun x => realDiagonalEntries_add B p q hne hall (Prod.snd ∘ x)) hspan ?_ ?_ hP hQ μ (by rw [hμ,hs])
  · intro x h₁ h₂ y hy
    obtain ⟨z,rfl⟩ := hy
    obtain ⟨h₃,h₄⟩ := hsupp x h₁ h₂
    obtain ⟨e,he⟩ := hbasis x h₃ h₄
    let j := TensorProduct.tensorTensorTensorComm ℂ ↥(π p).KFinite (E).Space ↥(π q).KFinite (w.pair 0 m).Space
    refine ⟨j.symm (z ⊗ₜ[ℂ] e),?_⟩
    change TensorProduct.map LinearMap.id k (j (j.symm _)) = z ⊗ₜ[ℂ] realDiagonalBasis u d m x
    rw [LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,LinearMap.id_apply,he]
  · intro y x hx
    refine lift_apply_mem G (LinearMap.range f) ?_ y.val hx
    rintro X _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add]; exact (LinearMap.range f).add_mem ha hb
    | tmul a b =>
      rw [realDiagonalAttach_action π s p q E (w.pair 0 m) F k hD]
      exact (LinearMap.range f).add_mem ((LinearMap.range f).add_mem
        ((LinearMap.range f).smul_mem _ ⟨_,rfl⟩) ⟨_,rfl⟩) ⟨_,rfl⟩

#check RealDiagonalCountImageStatement
end Langlands.NormalizedIntertwining.Archimedean
