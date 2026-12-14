import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSignedGrades
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealOrderedShiftReduction

/-! # One-sided diagonal translation and the discrete series diagram -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.LocalFactor.Archimedean LeviTensor UniversalEnvelopingAlgebra
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open scoped TensorProduct
open private upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private realCenteredPair_nontrivial inducedNontrivial_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
open private pair_cases pair_sum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealOrderedShiftReduction
attribute [local instance 100] LieRing.ofAssociativeRing

section Diagonal
variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p m : ℕ) (l : List ℂ)

/-- On the twisted diagonal tensor, an operator projected from the center
has image inside a compact Levi copy of the comparison coefficient. -/
def RealExteriorDiagonalImage : Prop :=
  ∃ (u : TranslationFrame N) (σ : Equiv.Perm (Fin N)) (hσ : Function.Involutive σ) (lam : Fin N → ℂ),
    l.Perm (List.ofFn lam) ∧
    let F := u.pair p m
    let E := (↥(kFiniteLeviProduct π) ⊗[ℂ] F.Space)
    ∃ (W : Type) (_inst : AddCommGroup W) (_modW : Module ℂ W)
      (ρ : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
      (g : E →ₗ[ℂ] W) (i : kFiniteLeviProduct J →ₗ[ℂ] E),
      Function.Injective g ∧ RealInducedDiagonalAction π s F ρ g ∧
      Function.Injective i ∧ (∀ y, realFactorAction π F (realFirstProjector B) (i y) = 0) ∧
      (∀ q y, i (compactLeviProductRep J q y) = realLeviTensorAction π F q (i y)) ∧
      ∃ z : (glReal N).envelopingCenter, realPairedNormalizedCharacter σ hσ lam z = 1 ∧
        ∀ y, lift ℂ ρ (realInducedCenterProjection B z).val (g y) ∈ (LinearMap.range i).map g

variable (τ : Equiv.Perm (Fin B.length))
local notation "P" => permutedBlocks (B := B) τ π
local notation "Q" => permutedBlocks (B := B) τ J
local notation "t" => permutedParameter (B := B) τ s

theorem realExteriorDiagonalImage_swap (hB : B.length = 2) (hJ : ∀ a, (J a).IsIrreducibleAdmissible)
    (hn : Nontrivial (inducedKFinite J s)) (hn' : Nontrivial (inducedKFinite Q t))
    (hs : RealInducedSupportCharacter J s l) (hs' : RealInducedSupportCharacter Q t l)
    (q : Fin B.length → ℕ) (hq : (∑ a, q a) = p)
    (hb : ∀ a, RealBlockExteriorShift (q a) m (π a) (J a))
    (hf : ∃ f : InducedMap P t π s, Function.Injective f.val)
    (h : RealExteriorDiagonalImage π J s p m l) :
    ∃ T : InducedMap Q t J s, Function.Bijective T.val := by
  subst p
  obtain ⟨u,σ,hσ,lam,hl,W,inst,modW,ρ,g,i,hg,ha,hi,hd,hk,hz⟩ := h
  let : AddCommGroup W := inst
  let : Module ℂ W := modW
  choose v hv using fun a => (hb a).embedding
  obtain ⟨hQ,hJ'⟩ := realExteriorTranslationOrders π J s u v q m τ hB hv hf
  obtain ⟨hlow,hhigh⟩ := realExteriorSignedGrades B u (∑ a, q a) m π
  let F := u.pair (∑ a, q a) m
  let χ := realPairedNormalizedCharacter σ hσ lam
  have : FiniteDimensional ℂ F.Space := by
    change FiniteDimensional ℂ (TranslationTensorIndex N (∑ a, q a) m → ℂ)
    infer_instance
  exact realSegmentCompactBound N B J hJ τ s t χ (realInducedTensorModule π s F)
    (realInducedSignedGrades π s F χ ρ g J s i hB hg ha hlow hhigh hi hd hk hz)
    ⟨hn,hs σ hσ lam hl,hJ'⟩ ⟨hn',hs' σ hσ lam hl,hQ⟩
end Diagonal

section Shift
variable (n k : Fin 2 → ℕ) (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
  (d : Fin 2 → RealBlock) (i j : Fin 2)

/-- Raise only the block with larger discrete parameter, allowing ties. -/
def RealOneSidedDiagonalShift : Prop :=
  ∃ (m : ℕ) (δ' : ∀ a, Block ℝ (n a + 1)) (π : Blocks ℝ (segmentBlockShape n k)),
    k 0 ≤ m ∧ (∀ a, (δ' a).IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem (δ' a) (realRaisedParameter d i m a)) ∧
    (∀ a, IsSegmentQuotient (π a) (δ' a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2)) ∧
    RealBlockExteriorShift (k i + 1) m (π i) (J i) ∧ π j = J j ∧
    RealExteriorDiagonalImage π J x (k i + 1) m (realSegmentExponentSupport k x d)
end Shift

/-- Diagonal image and block embedding hypotheses on the remaining upper lattice band. -/
def RealUpperDiagonalShifts : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ a, Block ℝ (n a + 1)) (J : Blocks ℝ (segmentBlockShape n k))
    (x : Fin 2 → ℂ) (d : Fin 2 → RealBlock),
    (∀ a, (δ a).IsIrreducibleAdmissible) →
    (∀ a, IsRealLanglandsParameter (δ a) [d a]) → (∀ a, IsRealUnitaryDiscreteBlock (d a)) →
    (∀ a, IsSegmentQuotient (J a) (δ a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2)) →
    0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x (realDiscreteParameter ∘ d) →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) →
    1 + |realDiscreteParameter (d 0) - realDiscreteParameter (d 1)| ≤ (k 0 : ℝ) + g →
    ∀ i j : Fin 2, i ≠ j → n i = 1 → 0 < realDiscreteParameter (d i) →
      0 ≤ realDiscreteParameter (d j) → realDiscreteParameter (d j) ≤ realDiscreteParameter (d i) →
      |(realSegmentComplexHead (k i) (x i) (d i)).re - (realSegmentComplexHead (k j) (x j) (d j)).re| ≤
        realDiscreteParameter (d i) - realDiscreteParameter (d j) → RealOneSidedDiagonalShift n k J x d i j

/-- Reduction of both point conclusions to the one-sided diagonal shifts. -/
def RealDiagonalShiftReductionStatement : Prop :=
  RealUpperDiagonalShifts → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realDiagonalShiftReduction : RealDiagonalShiftReductionStatement := by
  intro h
  apply realLatticeUpperWeightedReduction
  intro n k δ J x z hδ hJ htwo hk₀ hk₁ hlat g hgap hwide
  choose d hd hu hz using fun a => (hδ a).2
  have he : z = realDiscreteParameter ∘ d := funext fun a => (hz a).symm
  subst z
  have hr a := realDiscreteParameter_rank (hd a) (hu a)
  have hnonneg (a) : 0 ≤ realDiscreteParameter (d a) := by
    rcases hr a with h | h
    · exact h.2.ge
    · exact h.2.le
  have hbound := realLatticeUpperEndpointsBound n k δ x (realDiscreteParameter ∘ d)
    (fun a => (hδ a).2) hlat hgap
  obtain ⟨i,j,hij,hut⟩ : ∃ i j : Fin 2, i ≠ j ∧ realDiscreteParameter (d j) ≤ realDiscreteParameter (d i) := by
    rcases le_total (realDiscreteParameter (d 0)) (realDiscreteParameter (d 1)) with e | e
    · exact ⟨1,0,by decide,e⟩
    · exact ⟨0,1,by decide,e⟩
  have hi : n i = 1 ∧ 0 < realDiscreteParameter (d i) := by
    obtain ⟨a,ha⟩ := htwo
    have hpos := ((hr a).resolve_left (fun h => by omega)).2
    have hp : 0 < realDiscreteParameter (d i) := by
      rcases pair_cases i j hij a with rfl | rfl
      · exact hpos
      · exact lt_of_lt_of_le hpos hut
    exact (hr i).resolve_left fun h => hp.ne' h.2
  have hb : |(realSegmentComplexHead (k i) (x i) (d i)).re - (realSegmentComplexHead (k j) (x j) (d j)).re| ≤ realDiscreteParameter (d i) - realDiscreteParameter (d j) := by
    rw [realSegmentComplexHead_re _ _ _ (hu i),realSegmentComplexHead_re _ _ _ (hu j)]
    change |upperEndpoint k x i - upperEndpoint k x j| ≤ _
    rw [← abs_of_nonneg (sub_nonneg.mpr hut)]
    have hp : ∀ f : Fin 2 → ℝ, |f i - f j| = |f 0 - f 1| := by
      intro f
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact abs_sub_comm _ _
    rw [hp (upperEndpoint k x), abs_sub_comm]
    change _ ≤ |(realDiscreteParameter ∘ d) i - (realDiscreteParameter ∘ d) j|
    rw [hp (realDiscreteParameter ∘ d), abs_of_nonneg (show 0 ≤ upperEndpoint k x 1 - upperEndpoint k x 0 by
      change 0 ≤ g; rcases hgap with e | e <;> linarith)]
    exact hbound
  obtain ⟨m,δ',π,hm,hδ',hπ,hshift,hfix,hdiag⟩ :=
    h n k δ J x d (fun a => (hδ a).1) hd hu hJ hk₀ hk₁ hlat hgap hwide
      i j hij hi.1 hi.2 (hnonneg j) hut hb
  let z := realRaisedParameter d i m
  have hz : (m : ℝ) ≤ |z 0 - z 1| := by
    have ha : |z 0 - z 1| = |z i - z j| := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact abs_sub_comm _ _
    rw [ha]
    apply le_trans _ (le_abs_self _)
    simp [z, realRaisedParameter, hij.symm]
    linarith
  have hw : RealCenteredPairWeightedBound k x z := by
    have hm' : (k 0 : ℝ) ≤ m := by exact_mod_cast hm
    apply realCenteredPairWeightedBound_of_upper hk₁
    · rcases hgap with h | h <;> linarith
    · rcases hgap with h | h <;> linarith
  obtain ⟨f,hf⟩ := realCenteredPairWeightedSwap n k δ' π x z hδ' hπ hw
  let q := fun a : Fin 2 => if a = i then k i + 1 else 0
  let C := segmentBlockShape n k
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  have hδExist (i : Fin 2) : (δ i).IsIrreducibleAdmissible ∧
      ∃ v, IsDiscreteSeriesBlock realParameterSystem (δ i) v := ⟨(hδ i).1, (realDiscreteParameter ∘ d) i, (hδ i).2⟩
  have hJ' (i : Fin 2) := hJ (swapBlocks⁻¹ i)
  have hnz' := realCenteredPair_nontrivial (swapPair n) (swapPair k) (swappedDiscreteBlocks δ) J' x'
    (fun i => hδExist (swapBlocks⁻¹ i)) hJ'
  obtain ⟨hN, hC, hCoeffs, hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  refine realExteriorDiagonalImage_swap (B := C) π J x (k i + 1) m (realSegmentExponentSupport k x d)
    swapBlocks rfl (fun a => (hJ a).1) (realCenteredPair_nontrivial n k δ J x hδExist hJ)
    (inducedNontrivial_transport hN hC hCoeffs hParams hnz')
    (realCenteredSegmentCharacter n k δ J x d hδExist hd hJ)
    (realSegmentSupportCharacter n k δ J x d hδExist hd hJ swapBlocks) q ?_ ?_ ⟨f,hf.1⟩ hdiag
  · refine (pair_sum i j hij q).trans ?_
    simp [q,hij.symm]
  · intro a
    rcases pair_cases i j hij a with rfl | rfl
    · simpa [q] using hshift
    · exact Or.inl ⟨ite_eq_right hij.symm,hfix⟩

#check RealDiagonalShiftReductionStatement
end Langlands.NormalizedIntertwining.Archimedean
