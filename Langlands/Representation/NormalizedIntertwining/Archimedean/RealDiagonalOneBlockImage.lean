import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalZeroBlock
/-! # The diagonal image for one translated block -/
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
  (E : ModuleRep.{0,0,0} (glReal (B.size p)).harishChandraPair)
  (w : TranslationFrame (B.size q)) (l : List ℂ)
  (σ : Equiv.Perm (Fin (B.size p))) (hσ : Function.Involutive σ) (a : Fin (B.size p) → ℂ)
  (τ : Equiv.Perm (Fin (B.size q))) (hτ : Function.Involutive τ) (b : Fin (B.size q) → ℂ)
local notation "H" => w.pair 0 m
local notation "F" => u.pair d m
local notation "G" => realDiagonalTensorAction π s F p q
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))
local notation "χ" => realPairedNormalizedCharacter σ hσ a
local notation "ψ" => realPairedNormalizedCharacter τ hτ b
local instance oneGroup : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite) ⊗[ℂ] (F).Space) :=
  tensorGroup π F p q

private theorem support_list {n : ℕ} (r : List ℂ) (hr : r.length = n) :
    ∃ lam : Fin n → ℂ, r.Perm (List.ofFn lam) := by
  subst n
  exact ⟨r.get,List.Perm.of_eq (List.ofFn_get _).symm⟩

/-- For a one-sided translation, it suffices to isolate the separated coefficient
space locally and to have a central projection on the translated block. -/
def RealDiagonalOneBlockImageStatement : Prop :=
  p ≠ q → (∀ i, i = p ∨ i = q) → π q = J q →
  (l : Multiset ℂ) = realDiagonalShiftedSupport a (s p) + realDiagonalShiftedSupport b (s q) →
  RealSegmentCentralProjection χ (realBlockPairModule (J p))
    ((realBlockPairModule (π p)).tensorProduct E (fun _ _ h => (show (glReal _).IsPairTangent _ _ from h).1)) →
  (∀ z v, lift ℂ (realBlockPairModule (π q)).lieAction z.val v = ψ z • v) →
  ∀ (k : E.Space ⊗[ℂ] (H).Space →ₗ[ℂ] (F).Space), Function.Injective k →
    (∀ y, (F).lieAction (realBlockDirection (realFirstProjector B)) (k y) = 0) →
    (∀ (g : leviCompact ℝ B) y, k (TensorProduct.map
      (E.groupAction (realCompactMap _ (realCompactBlock g p)))
      ((H).groupAction (realCompactMap _ (realCompactBlock g q))) y) =
        (F).groupAction (realCompactLeviMap B g) (k y)) →
    (∀ (r : Matrix (Fin N) (Fin N) ℝ) y,
      k (leviTensorSum (E.lieAction (realBlockDirection (diagBlock B r p)))
        ((H).lieAction (realBlockDirection (diagBlock B r q))) y) =
          (F).lieAction (realBlockDirection (realDiagonalPart B r)) (k y)) →
    let c := realDiagonalAttach k (π p).KFinite (π q).KFinite
    (∀ μ : ∀ i, Fin (M i) → ℂ, (∑ i, realDiagonalBlockSupport B μ i) = (l : Multiset ℂ) →
      ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧
        ∀ x, lift ℂ G y.val x ∈ LinearMap.range c) →
    RealExteriorDiagonalImage π J s d m l

theorem realDiagonalOneBlockImage :
    RealDiagonalOneBlockImageStatement π J s p q u d m E w l σ hσ a τ hτ b := by
  rintro hne hall he hl ⟨z,i,r,hz,hi,_,hri,hir,_⟩ hq k hk hd hkK hkD c hsep
  have hn : l.length = N := by
    have huniv : Finset.univ = ({p,q} : Finset (Fin B.length)) := by
      ext i
      simp [hall i]
    have h := B.sum_eq
    rw [huniv,Finset.sum_pair hne] at h
    simpa [realDiagonalShiftedSupport,h] using congrArg Multiset.card hl
  obtain ⟨lam,hlam⟩ := support_list l hn
  obtain ⟨hj,hψ⟩ := realDiagonalZeroBlock w m (π q)
  have hj' : ∃ j : (J q).KFinite →ₗ[ℂ] ↥(π q).KFinite ⊗[ℂ] (H).Space,
      Function.Bijective j ∧ ∀ (g : unitaryCompact ℝ (B.size q)) v,
      j ((J q).gkRep (unitaryCompactMatrix ℝ _ g) v) =
        TensorProduct.map ((π q).gkRep (unitaryCompactMatrix ℝ _ g))
          ((H).groupAction (realCompactMap _ g)) (j v) := by rw [← he]; exact hj
  obtain ⟨j,hjbij,hjK⟩ := hj'
  refine realDiagonalFiberImage π J s p q u d m E H l hne hall lam hlam i j k
    (Function.LeftInverse.injective (g := r) (fun x => DFunLike.congr_fun hri x)) hjbij.1 hk hd
    (fun g v => hi.1 (realCompactMap _ g) v) hjK hkK hsep ?_
  intro μ hμ
  let T := LinearMap.range (c.comp (TensorProduct.map i j))
  let : AddCommGroup ((↥(π p).KFinite ⊗[ℂ] E.Space) ⊗[ℂ] (↥(π q).KFinite ⊗[ℂ] (H).Space)) :=
    @TensorProduct.addCommGroup ℂ _ (↥(π p).KFinite ⊗[ℂ] E.Space) (↥(π q).KFinite ⊗[ℂ] (H).Space) _ _ _ _
  refine realDiagonalLocalProjection (V := (↥(π p).KFinite ⊗[ℂ] E.Space) ⊗[ℂ] (↥(π q).KFinite ⊗[ℂ] (H).Space))
    B s p q σ hσ a τ hτ b G c T hne hall ?_ ⟨z,hz.trans_ne one_ne_zero,?_⟩ μ (hμ.trans hl)
  · intro t x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
    | tmul x y =>
      rw [realDiagonalAttach_center_right π s p q E H F k hkD hne,
        realDiagonalTranslatedAction,hψ t _ (hq t),TensorProduct.tmul_smul,map_smul]
  · intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact T.add_mem hx hy
    | tmul x y =>
      obtain ⟨v,rfl⟩ := hjbij.2 y
      rw [realDiagonalAttach_center_left π s p q E H F k hkD hne]
      refine ⟨r x ⊗ₜ[ℂ] v,?_⟩
      rw [LinearMap.comp_apply,TensorProduct.map_tmul]
      exact congrArg (fun y => c (y ⊗ₜ[ℂ] j v)) (DFunLike.congr_fun hir x)

#check RealDiagonalOneBlockImageStatement
end Langlands.NormalizedIntertwining.Archimedean
