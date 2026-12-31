import Langlands.Global.GeneralLinearResidualDatumImageCocycle
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Analysis.Meromorphic.RootFactorization

/-! # Cuspidal sections in the imaginary intertwining images -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Analysis.Meromorphic
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable (F : Type) [Field F] [NumberField F] (a : ℕ) {b : ℕ} (d : Fin b → ℕ)
    (hd : ∑ i, (d i + 1) = a + 1)
local notation "N" => (a + 1)
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))
local notation "fam" => family F N
local notation "B" => cuspidalDatumShape d hd
local notation "J" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) J
local notation "X" => ComplexCharacterParameter F P
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)
local notation "E" => datumBlockEquiv F a d hd
local notation "V" => datumSquareForms F a d hd
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : Mono (CommGroupScheme.groupHom ((fam).f J)).hom.hom.left :=
  ((fam).rootPresentation J).mono_groupHom_f

/-- A square-integrable expansion of the block permutation operator on a
chamber, evaluated at an imaginary point. The input and output use the
same parabolic, and the permutation preserves all block sizes. -/
def HasSlotExpansion (w : W) (v : Ad → ℂ) (z : Z) (u : Ad → ℂ) : Prop :=
  (∀ i, d (w i) = d i) ∧ (∀ i, (z i).re = 0) ∧ v ∈ V ∧
  ∃ (m : ℕ) (ψ : Fin m → Ad → ℂ) (q : Fin m → X → ℂ) (D : Set X),
    (∀ j, ψ j ∈ V) ∧ Set.range (imaginaryParameter F P) ⊆ D ∧
    (∀ j, IsMeromorphicInCoordinatesOn (q j) D) ∧
    (∃ R : ℝ, ∀ x : Z, (((fam).rootPresentation J)).IsRegularParameter (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) R ((E) x) →
      datumPermutationOperator F B w v x = ∑ j, q j ((E) x) • ψ j) ∧
    u = ∑ j, q j ((E) z) • ψ j

variable {F a d hd} {w : Equiv.Perm (Fin b)}

private theorem shape_eq (hw : ∀ i, d (w i) = d i) : (B).permute w.symm = B := by
  unfold cuspidalDatumShape Langlands.GeneralLinear.BlockShape.permute
  congr 1
  refine funext fun j => congrArg Nat.succ ?_
  simpa using (hw (w.symm j)).symm

namespace DatumGramContour
variable (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)

private theorem slot_operator {v : Ad → ℂ} (hv : v ∈ V) (hw : ∀ i, d (w i) = d i) (x : Z) :
    let i := C.indexOfSlot hc w
    let K := isIwasawaCompact_p F N J
    datumPermutationOperator F B w v x =
      K.intertwiningOperator K ((fam).iU J) ((fam).l J) ((fam).iU J)
        (C.c i) (C.ret i) (C.w i).val v ((E) x) := by
  have hs := (C.mem_weylSlots_iff hc w).mpr hw
  have ho : C.weylOrder hc (C.indexOfSlot hc w) = w.symm :=
    congrArg (fun t : W => t.symm) (C.weylSlot_indexOfSlot hc hs)
  have he := C.weylOrder_class hc (C.indexOfSlot hc w)
  rw [ho] at he
  exact datumPermutationOperator_eq F B w (congrArg (blockIndex F N) (shape_eq (hd := hd) hw))
    _ he _ _ (C.conjugation _) (C.retract _) v hv.1.1 x

theorem isSlotImage_iff {v u : Ad → ℂ} {z : Z} :
    C.IsSlotImage hc w v z u ↔ HasSlotExpansion F a d hd w v z u := by
  constructor
  · rintro ⟨hs,hz,hv,m,ψ,q,D,⟨hψ,hD,hq,R,hR⟩,he⟩
    have hw := (C.mem_weylSlots_iff hc w).mp hs
    refine ⟨hw,hz,hv,m,ψ,q,D,hψ,hD,hq,⟨R,?_⟩,?_⟩
    · intro x hx
      rw [C.slot_operator hc hv hw]
      funext y
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hR ((E) x) hx y
    · funext y
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,datumBlockEquiv_apply] using he y
  · rintro ⟨hw,hz,hv,m,ψ,q,D,hψ,hD,hq,⟨R,hR⟩,he⟩
    refine ⟨(C.mem_weylSlots_iff hc w).mpr hw,hz,hv,m,ψ,q,D,⟨hψ,hD,hq,R,?_⟩,?_⟩
    · intro lam hl y
      obtain ⟨x,rfl⟩ := (E).surjective lam
      have ht := hR x hl
      rw [C.slot_operator hc hv hw] at ht
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ht y
    · intro y
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,datumBlockEquiv_apply] using congrFun he y

end DatumGramContour

private theorem parameter_imaginary {z : Z} (hz : ∀ i, (z i).re = 0) :
    (E) z ∈ Set.range (imaginaryParameter F P) := by
  have heq : z = fun j => ((z j).im : ℂ) * Complex.I := by
    funext j
    exact Complex.ext (by simp [hz]) (by simp)
  rw [heq,datumBlockEquiv_apply]
  exact ⟨_,(datumBlockParameter_imaginary F B (fun j => (z j).im)).symm⟩

/-- Annihilating the chamber values by an arbitrary linear functional
annihilates the continued value as well. -/
theorem HasSlotExpansion.mem_of_regular {v u : Ad → ℂ} {z : Z}
    (H : HasSlotExpansion F a d hd w v z u) (L : Submodule ℂ (Ad → ℂ)) (R : ℝ)
    (hL : ∀ x : Z, (((fam).rootPresentation J)).IsRegularParameter (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) R ((E) x) →
      datumPermutationOperator F B w v x ∈ V → datumPermutationOperator F B w v x ∈ L) :
    u ∈ L := by
  obtain ⟨_,hz,_,m,ψ,q,D,hψ,hD,hq,⟨T,hT'⟩,he⟩ := H
  let : FiniteDimensional ℂ X := EisensteinLine.finiteDimensional_parameters ((fam).rootPresentation J) (fam).connectedReductive
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L u).mp ?_
  intro f hf
  have hm := MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const hq (fun j => f (ψ j))
  have h0 : IsMeromorphicInCoordinatesOn (fun _ : X => (0 : ℂ)) Set.univ :=
    isMeromorphicInCoordinatesOn_const _
  have hD' : (E) z ∈ D := hD (parameter_imaginary hz)
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine (((fam).rootPresentation J)).eqOn_of_regularParameter (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) (fam).connectedReductive hm h0 (max R T)
    ?_ (show (E) z ∈ (⋂ _ : Fin m, D) ∩ Set.univ from
      ⟨Set.mem_iInter.mpr fun _ => hD',Set.mem_univ _⟩)
  intro lam hl
  obtain ⟨x,rfl⟩ := (E).surjective lam
  have hx := hT' x (fun α hα => (le_max_right R T).trans_lt (hl α hα))
  have hv : datumPermutationOperator F B w v x ∈ V := by
    rw [hx]
    exact (V).sum_mem fun j _ => (V).smul_mem _ (hψ j)
  have h := (Submodule.mem_dualAnnihilator f).mp hf _
    (hL x (fun α hα => (le_max_left R T).trans_lt (hl α hα)) hv)
  rw [hx,map_sum] at h
  simpa only [map_smul,smul_eq_mul] using h

theorem HasSlotExpansion.permutedSection [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} {φ : AdelicGL F N → ℂ}
    {u : Ad → ℂ} {z : Z} (H : HasSlotExpansion F a d hd w (φ ∘ adelicHomeomorph F N) z u)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    IsCuspidalDatumSection (fun i => d (w.symm i)) (permutedSum d hd w)
      (fun i => S (w.symm i)) (u ∘ (adelicHomeomorph F N).symm) := by
  obtain ⟨R,hR⟩ := exists_datumPermutationDominated F B w (mem_datumAutomorphicSpace hS hφ)
  apply isCuspidalDatumSection_of_mem_datumCoefficientSpace
  apply H.mem_of_regular _ R
  intro x hx hv
  apply datumPermutationOperator_mem_datumCoefficientSpace hS hφ w (hR x hx)
  rw [shape_eq (hd := hd) H.1]
  exact hv.1

/-- For an adjacent interchange, translate the expansion by an imaginary
parameter in the kernel of the adjacent difference. -/
theorem HasSlotExpansion.adjacent {i j : Fin b} (hij : i.val + 1 = j.val)
    {v u : Ad → ℂ} {z s : Z} (H : HasSlotExpansion F a d hd (Equiv.swap i j) v z u)
    (hs : ∀ k, (s k).re = 0) (he : z i - z j = s i - s j) :
    HasSlotExpansion F a d hd (Equiv.swap i j) v s u := by
  obtain ⟨hw,hz,hv,m,ψ,q,D,hψ,hD,hq,⟨R,hR⟩,hu⟩ := H
  let δ := z - s
  have hδ : ∀ k, (δ k).re = 0 := by simp [δ, hz, hs]
  obtain ⟨y, hy⟩ := parameter_imaginary (F := F) (hd := hd) hδ
  refine ⟨hw,hs,hv,m,ψ,(fun j lam => q j (lam + (E) δ)),(· + (E) δ) ⁻¹' D,
    hψ,?_,(fun j => (hq j).comp_add_const _),⟨R,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hD ⟨x + y, by rw [map_add, hy]⟩
  · intro x hx
    have hreg : (((fam).rootPresentation J)).IsRegularParameter (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) R ((E) (x + δ)) := by
      rw [map_add, ← hy]
      exact (EisensteinLine.isRegularParameter_add_imaginaryParameter ((fam).rootPresentation J) (((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1) ((fam).maximalSplit.isSplitSubtorus.1) _ _).mpr hx
    have hgap : x i - x j = (x + δ) i - (x + δ) j := by
      simp only [δ,Pi.add_apply,Pi.sub_apply]
      linear_combination -he
    have hop : datumPermutationOperator F B (Equiv.swap i j) v x =
        datumPermutationOperator F B (Equiv.swap i j) v (x + δ) := by
      have h : i.val + 1 < b := hij.symm ▸ j.isLt
      have hj : j = ⟨i.val + 1,h⟩ := Fin.ext hij.symm
      rw [hj] at hgap ⊢
      exact datumPermutationOperator_adjacent_congr F B i.val h hv.1 hgap
    rw [hop,hR _ hreg,map_add]
  · have ht : (E) s + (E) δ = (E) z := by
      rw [← map_add, show s + δ = z by unfold δ; abel]
    simpa only [ht] using hu

end Langlands.Global.GeneralLinearResidual
