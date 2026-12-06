import Langlands.Shimura.PEL.HarrisCoefficientLieIrreducible
import Langlands.Shimura.Unitary.HarrisUnitaryTangentTensorWeights
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The extremal weight in the Harris summand cochain source -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every nonzero finite-dimensional module of a product of general linear
Lie algebras has a highest vector for the order given by a real diagonal. -/
theorem exists_productHighestWeightFor {I : Type*} [Fintype I] [DecidableEq I]
    {n : I → ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : ∀ i, Fin (n i) → ℝ) :
    ∃ (v : V) (wt : ∀ i, Fin (n i) → ℂ), IsProductHighestWeightVectorFor ξ c wt v := by
  let p (i : I) := Tuple.sort (fun j => -(c i j))
  have hp (i : I) : Antitone (c i ∘ p i) := by
    intro j k hjk
    have h := Tuple.monotone_sort (fun a => -(c i a)) hjk
    exact neg_le_neg_iff.mp h
  let s : GLProd ℂ n ≃ₗ⁅ℂ⁆ GLProd ℂ n :=
    (AlgEquiv.piCongrRight fun i => Matrix.reindexAlgEquiv ℂ ℂ (p i).symm).toLieEquiv
  let ξ' := ξ.comp s.symm.toLieHom
  obtain ⟨v, wt, ⟨hv, hvup, hvdiag⟩, -⟩ := exists_productHighestWeight ξ'
  have hs (X : GLProd ℂ n) : ξ' (s X) = ξ X := by
    change ξ (s.symm (s X)) = ξ X
    rw [LieEquiv.symm_apply_apply]
  refine ⟨v, fun i j => wt i ((p i).symm j), hv, ?_, ?_⟩
  · intro X hX
    rw [← hs]
    apply hvup
    intro i a b hab
    exact hX i (p i a) (p i b) (hp i hab)
  · intro X hX
    rw [← hs, hvdiag]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, wt i j * X i (p i j) (p i j)) =
        ∑ j, wt i ((p i).symm j) * X i j j
      simpa only [Equiv.symm_apply_apply] using
        Equiv.sum_comp (p i) (fun j => wt i ((p i).symm j) * X i j j)
    · intro i a b hab
      exact hX i _ _ ((p i).injective.ne hab)

end Langlands.Archimedean.Kostant

namespace Langlands.Shimura.KottwitzReal

open private harrisUnitaryTangentExterior_basis_weight_le
  from Langlands.Shimura.Unitary.HarrisUnitaryTangentTensorWeights

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "Kc" => harrisUnitaryCompact n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "T" => HarrisUnitaryLieAlgebra n Places ⧸ LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "Coefficient" => (D.rationalInvolution.baseChange L).AlgebraicRepresentation W
local notation "ξ" => ℂ ⊗[L] W
local notation "Vd" => Module.Dual ℂ ξ
local notation "B" => Fin (n - 1) ⊕ Fin (n - 1)

local instance harrisPacketSummandCochainWeightsPlacesFintype : Fintype Places := Fintype.ofFinite Places

/-- The diagonal circle on the source of the Harris compact intertwiners. -/
def harrisPacketSummandCochainSourceCircle (coeff : Coefficient)
    (c : Places → Fin n → ℤ) (q : ℕ) :
    Representation ℂ Circle ((⋀[ℂ]^q T) ⊗[ℂ] Vd) := by
  let κ : Representation ℂ Kc ξ := (D.coefficientKRepresentation C coeff).comp (ι).groupHom
  let τ := Representation.tprod ((Q).tangentExteriorAction q) (Representation.dual κ)
  exact MonoidHom.comp τ (harrisUnitaryCompactDiagonalCircle d₀ c)

omit [FiniteDimensional L W] in
private theorem harrisPacketSummandCochainSourceCircle_apply (coeff : Coefficient)
    (c : Places → Fin n → ℤ) (q : ℕ) (z : Circle) :
    harrisPacketSummandCochainSourceCircle D C coeff c q z =
      TensorProduct.map ((Q).tangentExteriorAction q (harrisUnitaryCompactCircle d₀ (c d₀) z))
        (Representation.dual (k := ℂ) (V := ξ) (harrisPacketCoefficientCircle D C coeff c) z) := by
  simp only [harrisPacketSummandCochainSourceCircle, MonoidHom.comp_apply,
    Representation.tprod_apply, Representation.dual_apply,
    harrisUnitaryTangentExteriorAction_comp_diagonalCircle, harrisPacketCoefficientCircle,
    map_inv]

/-- The extremal weight of the actual dual coefficient in a regular diagonal
circle is the highest weight line evaluated on the circle. -/
theorem exists_harrisPacketCoefficientDualCircle_topWeight (coeff : Coefficient)
    (hirr : IsIrreducibleCoefficient D coeff) {c : Places → Fin n → ℤ}
    (hc : ∀ i, Function.Injective (c i)) :
    ∃ (v : Vd) (wt : Places → Fin n → ℂ) (l : ℤ),
      Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
        ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
        (fun i j => (c i j : ℝ)) wt v ∧
      (∑ i, ∑ j, wt i j * (c i j : ℂ)) = (l : ℂ) ∧
      circleWeightSpace (V := Vd)
        (Representation.dual (k := ℂ) (G := Circle) (V := ξ)
          (harrisPacketCoefficientCircle D C coeff c)) l = Submodule.span ℂ {v} ∧
      ∀ m > l, circleWeightSpace (V := Vd)
        (Representation.dual (k := ℂ) (G := Circle) (V := ξ)
          (harrisPacketCoefficientCircle D C coeff c)) m = ⊥ := by
  let π := (contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom
  let θ : Representation ℂ Circle Vd := Representation.dual (harrisPacketCoefficientCircle D C coeff c)
  have hπ := isIrreducibleLieRepresentation_harrisUnitaryDualCoefficient D C coeff hirr
  let _ : Nontrivial Vd := hπ.1
  have hc' (i : Places) : Function.Injective (fun j => (c i j : ℝ)) := by
    intro a b hab
    apply hc i
    change (c i a : ℝ) = (c i b : ℝ) at hab
    exact_mod_cast hab
  obtain ⟨v, wt, hv⟩ := Kostant.exists_productHighestWeightFor (n := fun _ => n) π _
  let G := π (harrisPacketCoefficientCircleGrading c)
  let l₀ := ∑ i, ∑ j, wt i j * (c i j : ℂ)
  have hθ : HasCircleDifferential θ G := hasCircleDifferential_harrisPacketCoefficientCircle_dual D C coeff c
  have h := Kostant.productDiagonalGrading_eigenspaces (n := fun _ => n) π hπ hc' hv
  have htop : G.eigenspace l₀ = Submodule.span ℂ {v} ∧
      ∀ μ : ℂ, l₀.re < μ.re → G.eigenspace μ = ⊥ := by
    dsimp only at h
    simp only [Complex.ofReal_intCast] at h
    exact h
  have hvtop : v ∈ G.eigenspace l₀ := htop.1.symm ▸ Submodule.mem_span_singleton_self v
  obtain ⟨l, hl⟩ := hθ.exists_int_of_eigen hv.1 (Module.End.mem_eigenspace_iff.mp hvtop)
  refine ⟨v, wt, l, hv, hl, ?_, ?_⟩
  · change circleWeightSpace (fun z => θ z) l = Submodule.span ℂ {v}
    rw [hθ.circleWeightSpace_eq_eigenspace, ← hl, htop.1]
  · intro m hm
    change circleWeightSpace (fun z => θ z) m = ⊥
    rw [hθ.circleWeightSpace_eq_eigenspace]
    apply htop.2
    rw [hl, Complex.intCast_re, Complex.intCast_re]
    exact_mod_cast hm

set_option maxHeartbeats 3000000 in
/-- The weight obtained by adding the two extremal weights of the cochain
source occurs with multiplicity one in degree `n - 1` alone. -/
theorem finrank_harrisPacketSummandCochainSourceCircle_topWeight (coeff : Coefficient)
    (hirr : IsIrreducibleCoefficient D coeff) {c : Places → Fin n → ℤ} (hc : ∀ i, Function.Injective (c i)) :
    ∃ (v : Vd) (weight : Places → Fin n → ℂ) (l : ℤ),
      Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
        ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
        (fun i j => (c i j : ℝ)) weight v ∧
      (∑ i, ∑ j, weight i j * (c i j : ℂ)) = (l : ℂ) ∧
      (∀ q : ℕ, finrank ℂ (circleWeightSpace (V := (⋀[ℂ]^q T) ⊗[ℂ] Vd)
        (fun z => harrisPacketSummandCochainSourceCircle D C coeff c q z)
        (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l)) =
        if q = n - 1 then 1 else 0) ∧
      ∀ (q : ℕ) (k : ℤ), harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l < k →
        circleWeightSpace (V := (⋀[ℂ]^q T) ⊗[ℂ] Vd)
          (fun z => harrisPacketSummandCochainSourceCircle D C coeff c q z) k = ⊥ := by
  have hcoeff := exists_harrisPacketCoefficientDualCircle_topWeight (L := L) (W := W)
    D C coeff hirr (c := c) hc
  obtain ⟨v, weight, l, hv, hl, hline, habove⟩ := hcoeff
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  let b := harrisUnitaryTangentBasis d₀ C.rank_gt_one
  let β : Circle → Module.End ℂ Vd := Representation.dual (k := ℂ) (G := Circle) (V := ξ)
    (harrisPacketCoefficientCircle D C coeff c)
  let wt := harrisUnitaryTangentWeight C.rank_gt_one (c d₀)
  let w (q : ℕ) (s : Set.powersetCard B q) := ∑ i ∈ s.val, wt i
  have hz (q : ℕ) : (fun z => harrisPacketSummandCochainSourceCircle D C coeff c q z) =
      (fun z => TensorProduct.map ((Q).tangentExteriorAction q
        (harrisUnitaryCompactCircle d₀ (c d₀) z)) (β z)) := by
    funext z
    exact harrisPacketSummandCochainSourceCircle_apply D C coeff c q z
  have hbound (q : ℕ) (s : Set.powersetCard B q) :
      w q s ≤ harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) :=
    harrisUnitaryTangentExterior_basis_weight_le d₀ C.rank_gt_one (c d₀) s
  have hweight (q : ℕ) (s : Set.powersetCard B q) :
      b.exteriorPower q s ∈ circleWeightSpace (fun z => (Q).tangentExteriorAction q
        (harrisUnitaryCompactCircle d₀ (c d₀) z)) (w q s) :=
    exteriorPower_basis_mem_circleWeightSpace b wt
      (harrisUnitaryTangentBasis_mem_circleWeightSpace d₀ C.rank_gt_one (c d₀)) s
  refine ⟨v, weight, l, hv, hl, fun q => ?_, fun q k hk => ?_⟩
  · have hex := finrank_tensor_circleWeightSpace_top (β := β) (b.exteriorPower q) (w q)
      (hweight q) (hbound q) habove
    have ht := finrank_harrisUnitaryTangentExterior_topWeight d₀ C.rank_gt_one (hc d₀) q
    have hd : finrank ℂ (circleWeightSpace β l) = 1 := by
      rw [show circleWeightSpace β l = Submodule.span ℂ {v} from hline]
      exact finrank_span_singleton hv.1
    exact (congrArg (fun γ => finrank ℂ
      (circleWeightSpace γ (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l))) (hz q)).trans
      (hex.trans ((congrArg₂ Nat.mul ht hd).trans (Nat.mul_one _)))
  · exact (congrArg (fun γ => circleWeightSpace γ k) (hz q)).trans
      (tensor_circleWeightSpace_eq_bot_of_lt (β := β) (b.exteriorPower q) (w q) (hweight q)
        (hbound q) habove hk)

end Langlands.Shimura.KottwitzReal
