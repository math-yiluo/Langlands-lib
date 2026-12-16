import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCharacterSegmentDiscreteSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorTranslation

/-! # One exterior step for a pair of centered real segments -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic
open Langlands.LocalFactor.Archimedean Langlands.Archimedean.Kostant
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.Classification.SegmentProductCuspidalEmbedding
open private realCenteredPair_nontrivial inducedNontrivial_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
attribute [local instance 100] LieRing.ofAssociativeRing
open private support_list from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalOneBlockImage

/-- Separation at a multiset of complex exponents, with no chosen enumeration
of the total character or order on the two inducing blocks. -/
def DualExteriorSeparation {m n : ℕ} (X : Block ℝ m) (Y : Block ℝ n) (s t : ℂ)
    (p : ℕ) (a : Fin m → ℂ) (l : Multiset ℂ) : Prop :=
  ∀ u v, u+v = p → ∀ (a' : Fin m → ℂ) (b' : Fin n → ℂ),
    realDiagonalShiftedSupport a' s + realDiagonalShiftedSupport b' t = l →
    DualExteriorSupport X u (1/2) a' → DualExteriorSupport Y v (1/2) b' →
    u = p ∧ dualExteriorCharacter a' = dualExteriorCharacter a
#check DualExteriorSeparation

variable (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
  (π J : Blocks ℝ (segmentBlockShape n k)) (s x : Fin 2 → ℂ) (d : Fin 2 → RealBlock) (i j : Fin 2)
local notation "C" => segmentBlockShape n k

/-- A bijective swap for the starting pair descends to the pair of centered
segments when the single projection is separated at their combined spectrum. -/
def RealDualExteriorCentered : Prop :=
  (∀ l, (δ l).IsIrreducibleAdmissible) → (∀ l, IsRealLanglandsParameter (δ l) [d l]) →
  (∀ l, IsRealUnitaryDiscreteBlock (d l)) →
  (∀ l, IsSegmentQuotient (J l) (δ l) (k l) (n l).succ_pos rfl (-(k l : ℝ)/2)) →
  i ≠ j → n i = 1 → s i = x i → x j - s j = 1/2 → π j = J j →
  (∃ a : Fin ((k i + 1) * (n i + 1)) → ℂ,
    RealSegmentCentralProjection (dualExteriorCharacter a) (realBlockPairModule (J i))
      (dualExteriorTensor (π i) (k i + 1) (1/2)) ∧
    DualExteriorSeparation (π i) (π j) (s i) (s j) (k i + 1) a
      (realSegmentBlockSpectrum (k i) (x i) (d i) + realSegmentBlockSpectrum (k j) (x j) (d j))) →
  (∃ f : InducedMap (permutedBlocks (B := C) swapBlocks π) (permutedParameter (B := C) swapBlocks s)
    π s, Function.Bijective f.val) →
  ∃ T : InducedMap (permutedBlocks (B := C) swapBlocks J) (permutedParameter (B := C) swapBlocks x)
    J x, Function.Bijective T.val

#check RealDualExteriorCentered

theorem realDualExteriorCentered : RealDualExteriorCentered n k δ π J s x d i j := by
  rintro hδ hd hu hJ hij hi hsi hsj he ⟨a,hp,hsep⟩ hf
  have hdis (l : Fin 2) : (δ l).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ l) t :=
    ⟨hδ l,realDiscreteParameter (d l),d l,hd l,hu l,rfl⟩
  obtain ⟨lam,hl⟩ := support_list _ (length_realSegmentExponentSupport n k δ x d hd)
  have hn := realCenteredPair_nontrivial n k δ J x hdis hJ
  have hJ' : ∀ l, (J l).IsIrreducibleAdmissible := fun l => (hJ l).1
  obtain ⟨u,hbu⟩ := realInducedCompactPermutation _ C J hJ' swapBlocks x (permutedParameter (B := C) swapBlocks x)
  have hord : i < j ∨ swapBlocks i < swapBlocks j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  refine realDualExteriorSwap (B := C) π J s x (k i+1) (1/2) lam swapBlocks i j rfl hord hJ' hn
    (Function.Injective.nontrivial hbu.1)
    (realCenteredSegmentCharacter n k δ J x d hdis hd hJ (Equiv.refl _) (fun _ => rfl) lam hl)
    (realSegmentSupportCharacter n k δ J x d hdis hd hJ swapBlocks (Equiv.refl _) (fun _ => rfl) lam hl)
    ⟨?_,hsi,hsj,he,a,hp,?_⟩ hf
  · change (((k i+1)*(n i+1) : ℕ) : ℂ) * (1/2) = ((k i+1 : ℕ) : ℂ)
    rw [hi]
    push_cast
    ring
  · have heq : (List.ofFn lam : Multiset ℂ) =
        realSegmentBlockSpectrum (k i) (x i) (d i) + realSegmentBlockSpectrum (k j) (x j) (d j) := by
      rw [← Multiset.coe_eq_coe.mpr hl,realSegmentExponentSupport_sum k x d hu,Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact add_comm _ _
    intro u v huv a' b' hab
    exact hsep u v huv a' b' (hab.trans heq)

end Langlands.NormalizedIntertwining.Archimedean
