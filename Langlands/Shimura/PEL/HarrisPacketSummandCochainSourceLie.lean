import Langlands.Shimura.Unitary.HarrisUnitaryTangentLieDifferential
import Langlands.Shimura.PEL.HarrisPacketSummandCochainSource
import Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCochains
import Langlands.Shimura.PEL.HarrisPacketSummandCochainRootWeight

/-! # The compact Lie algebra action on the compact source of the Harris cochains -/

noncomputable section

open Algebra NumberField Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean
open private hasDerivAt_unitaryCoefficient
  from Langlands.Shimura.PEL.HarrisPacketSummandUnitaryCochains
open private continuous_exteriorAction_coefficients continuous_dual_coefficients
  continuous_tprod_coefficients from Langlands.Representation.Archimedean.RelativeCohomologyFiniteness
open private continuous_coefficientKRepresentation_coefficient
  from Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
open private continuous_harrisUnitary_tangent_coefficients
  from Langlands.Shimura.PEL.HarrisPacketSummandCochainSource
open private harrisUnitaryTangentExterior_basis_weight_le
  from Langlands.Shimura.Unitary.HarrisUnitaryTangentTensorWeights
open private card_positive_tangentWeights
  from Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights
open private exists_weight_harrisPacketCoefficientDualCircle_of_highestWeight
  from Langlands.Shimura.PEL.HarrisPacketSummandCochainRootWeight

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
  {W : Type a} [AddCommGroup W] [Module L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "Kc" => harrisUnitaryCompact n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "𝔨" => harrisUnitaryCompactLie n Places d₀
local notation "T" => HarrisUnitaryLieAlgebra n Places ⧸ LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "ξ" => ℂ ⊗[L] W
local notation "Vd" => Module.Dual ℂ ξ


local instance harrisPacketSummandCochainSourceLiePlacesFintype : Fintype Places :=
  Fintype.ofFinite Places

local instance harrisPacketSummandCochainSourceLieFinite : FiniteDimensional ℂ 𝔲 :=
  inferInstanceAs (FiniteDimensional ℂ (Places → Matrix (Fin n) (Fin n) ℂ))

variable {D} in
/-- The dimension of `Λ^q(𝔲/𝔨)`. -/
def harrisCochainExteriorDim (q : ℕ) : ℕ := Module.finrank ℂ (⋀[ℂ]^q T)

local notation "Λ'[" q "]" => Fin (harrisCochainExteriorDim C q) → ℂ

variable {D} in
/-- Coordinates on `Λ^q(𝔲/𝔨)` from a chosen basis. -/
def harrisCochainExteriorEquiv (q : ℕ) : (⋀[ℂ]^q T) ≃ₗ[ℂ] Λ'[q] :=
  (Module.finBasis ℂ (⋀[ℂ]^q T)).equivFun

variable {D} in
/-- The exterior tangent action of the compact group in the coordinates
`harrisCochainExteriorEquiv`. -/
def harrisCochainExteriorModelAction (q : ℕ) : Representation ℂ Kc (Λ'[q]) :=
  transportRepresentation (harrisCochainExteriorEquiv C q) ((Q).tangentExteriorAction q)

variable {D} in
/-- The derivation action of the compact Lie algebra on `Λ^q(𝔲/𝔨)` in coordinates. -/
def harrisCochainExteriorModelLie (q : ℕ) : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (Λ'[q]) :=
  (harrisCochainExteriorEquiv C q).lieConj.toLieHom.comp (harrisUnitaryTangentExteriorLie d₀ q)

/-- The compact cochain source with the exterior factor in coordinates. -/
def harrisPacketSummandCochainSourceModel (q : ℕ) :
    Representation ℂ Kc ((Λ'[q]) ⊗[ℂ] Vd) :=
  (harrisCochainExteriorModelAction C q).tprod
    (Representation.dual ((D.coefficientKRepresentation C coeff).comp (ι).groupHom))

/-- The action of the compact Lie algebra on the coordinate model of the compact cochain source:
the derivation action on the exterior factor tensored with the contragredient of the coefficient
Lie action. -/
def harrisPacketSummandCochainSourceModelLie (q : ℕ) :
    𝔨 →ₗ⁅ℂ⁆ Module.End ℂ ((Λ'[q]) ⊗[ℂ] Vd) :=
  lieTensorRepresentation (harrisCochainExteriorModelLie C q)
    ((contragredientLie (D.coefficientLie coeff)).comp ((ι).lieHom.comp (𝔨).incl))

/-- The coordinate identification of the compact cochain source with its model. -/
def harrisPacketSummandCochainSourceModelEquiv (q : ℕ) :
    ((⋀[ℂ]^q T) ⊗[ℂ] Vd) ≃ₗ[ℂ] ((Λ'[q]) ⊗[ℂ] Vd) :=
  TensorProduct.congr (harrisCochainExteriorEquiv C q) (LinearEquiv.refl ℂ Vd)

/-- The coordinate identification intertwines the compact group actions. -/
theorem harrisPacketSummandCochainSourceModelEquiv_apply (q : ℕ) (g : Kc)
    (u : (⋀[ℂ]^q T) ⊗[ℂ] Vd) :
    harrisPacketSummandCochainSourceModelEquiv D C q
        (harrisPacketSummandCochainSource D C coeff q g u) =
      harrisPacketSummandCochainSourceModel D C coeff q g
        (harrisPacketSummandCochainSourceModelEquiv D C q u) := by
  exact congr_tprod_transportRepresentation (harrisCochainExteriorEquiv C q)
    ((Q).tangentExteriorAction q)
    (Representation.dual ((D.coefficientKRepresentation C coeff).comp (ι).groupHom)) g u

/-- The coordinate model of the compact cochain source has the compact Lie algebra action as
its weak derivative along tangent curves of the compact group. -/
theorem hasDerivAt_harrisPacketSummandCochainSourceModel [FiniteDimensional L W] (q : ℕ)
    {γ : ℝ → Kc} {X : 𝔲} (hX : X ∈ 𝔨) (hγ : (Q).IsTangent γ X)
    (u : (Λ'[q]) ⊗[ℂ] Vd) (Λ : (Λ'[q]) ⊗[ℂ] Vd →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => Λ (harrisPacketSummandCochainSourceModel D C coeff q (γ t) u))
      (Λ (harrisPacketSummandCochainSourceModelLie D C coeff q ⟨X, hX⟩ u)) 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := Places) (d := d₀) hn
  have h0 : γ 0 = 1 := hcomp.tangent_zero γ X hγ
  refine hasDerivAt_tprod_of_hasDerivAt _ _ γ h0 _ _ (fun w ℓ => ?_) (fun f Λ' => ?_) u Λ
  · exact hasDerivAt_transportRepresentation (harrisCochainExteriorEquiv C q)
      ((Q).tangentExteriorAction q) γ (harrisUnitaryTangentExteriorLie d₀ q ⟨X, hX⟩)
      (fun v μ => hasDerivAt_harrisUnitaryTangentExteriorAction d₀ hn q hγ hX v μ) w ℓ
  · exact hasDerivAt_dual_of_hasDerivAt_inv
      ((D.coefficientKRepresentation C coeff).comp (ι).groupHom) γ
      (D.coefficientLie coeff ((ι).lieHom X))
      (fun v ℓ => by
        have h' := hasDerivAt_unitaryCoefficient D C coeff
          (harrisUnitaryStabilizerPair_isTangent_inv d₀ hn hγ) v ℓ
        rw [map_neg, map_neg] at h'
        exact h') f Λ'

/-! ## Transport of circle weights, semisimplicity and subrepresentations -/

set_option maxHeartbeats 8000000 in
/-- Every subrepresentation of the coordinate model comes from an equivalent subrepresentation of
the compact source. -/
theorem exists_harrisPacketSummandCochainSource_equiv_model (q : ℕ)
    (U' : Subrepresentation (harrisPacketSummandCochainSourceModel D C coeff q)) :
    ∃ U : Subrepresentation (harrisPacketSummandCochainSource D C coeff q),
      Nonempty (U.toRepresentation.Equiv U'.toRepresentation) := by
  let Φ := harrisPacketSummandCochainSourceModelEquiv (L := L) (W := W) D C q
  let U : Subrepresentation (harrisPacketSummandCochainSource D C coeff q) :=
    ⟨U'.toSubmodule.comap Φ.toLinearMap, fun g v hv => by
      change Φ (harrisPacketSummandCochainSource D C coeff q g v) ∈ U'.toSubmodule
      rw [harrisPacketSummandCochainSourceModelEquiv_apply]
      exact U'.apply_mem_toSubmodule g hv⟩
  have hmap : U.toSubmodule.map Φ.toLinearMap = U'.toSubmodule :=
    Submodule.map_comap_eq_of_surjective Φ.surjective _
  let e : U.toSubmodule ≃ₗ[ℂ] U'.toSubmodule :=
    (Φ.submoduleMap U.toSubmodule).trans (LinearEquiv.ofEq _ _ hmap)
  refine ⟨U, ⟨Representation.Equiv.mk e fun g => LinearMap.ext fun v => Subtype.ext ?_⟩⟩
  change Φ (harrisPacketSummandCochainSource D C coeff q g v) =
    harrisPacketSummandCochainSourceModel D C coeff q g (Φ v)
  exact harrisPacketSummandCochainSourceModelEquiv_apply D C coeff q g v

/-- The coordinate model of the compact source is semisimple: its matrix coefficients are
continuous on the compact group. -/
theorem isSemisimple_harrisPacketSummandCochainSourceModel [FiniteDimensional L W] (q : ℕ) :
    Representation.IsSemisimpleRepresentation (k := ℂ) (G := Kc) (V := (Λ'[q]) ⊗[ℂ] Vd)
      (harrisPacketSummandCochainSourceModel D C coeff q) := by
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n Places d₀
  let κ : Representation ℂ Kc (ℂ ⊗[L] W) := (D.coefficientKRepresentation C coeff).comp (ι).groupHom
  have hκ (x : ℂ ⊗[L] W) (l : Module.Dual ℂ (ℂ ⊗[L] W)) : Continuous fun k : Kc => l (κ k x) :=
    (continuous_coefficientKRepresentation_coefficient D C coeff x l).comp
      (continuous_actualUnitaryPairInclusion D C)
  have hT (x : ⋀[ℂ]^q T) (l : Module.Dual ℂ (⋀[ℂ]^q T)) :
      Continuous fun k : Kc => l ((Q).tangentExteriorAction q k x) :=
    continuous_exteriorAction_coefficients (Q).tangentAction
      (continuous_harrisUnitary_tangent_coefficients D C) q x l
  have hT' (w : Λ'[q]) (l : Module.Dual ℂ (Λ'[q])) :
      Continuous fun k : Kc => l (harrisCochainExteriorModelAction C q k w) :=
    hT ((harrisCochainExteriorEquiv C q).symm w)
      (l.comp (harrisCochainExteriorEquiv C q : (⋀[ℂ]^q T) →ₗ[ℂ] Λ'[q]))
  apply Langlands.Representation.CompactFinite.isSemisimple_of_continuous_coefficients
  exact continuous_tprod_coefficients (harrisCochainExteriorModelAction C q) κ.dual hT'
    (continuous_dual_coefficients κ hκ)

/-! ## Circle weights of the coordinate model -/

/-- The diagonal circle acts on the coordinate model through the circle of the distinguished
exponents on the exterior factor and the coefficient circle on the dual factor. -/
theorem harrisPacketSummandCochainSourceModel_diagonalCircle (c : Places → Fin n → ℤ) (q : ℕ)
    (z : Circle) :
    harrisPacketSummandCochainSourceModel D C coeff q (harrisUnitaryCompactDiagonalCircle d₀ c z) =
      TensorProduct.map ((harrisCochainExteriorEquiv C q).conj
          ((Q).tangentExteriorAction q (harrisUnitaryCompactCircle d₀ (c d₀) z)))
        (Representation.dual (k := ℂ) (V := ξ) (harrisPacketCoefficientCircle D C coeff c) z) := by
  have h1 : harrisCochainExteriorModelAction C q (harrisUnitaryCompactDiagonalCircle d₀ c z) =
      (harrisCochainExteriorEquiv C q).conj
        ((Q).tangentExteriorAction q (harrisUnitaryCompactDiagonalCircle d₀ c z)) := rfl
  simp only [harrisPacketSummandCochainSourceModel, Representation.tprod_apply, h1,
    harrisUnitaryTangentExteriorAction_comp_diagonalCircle, Representation.dual_apply,
    harrisPacketCoefficientCircle, MonoidHom.comp_apply, map_inv]

set_option maxHeartbeats 3000000 in
/-- In degree `n - 1` the coordinate model has a line at the sum of the top tangent weight and
the top weight `l` of the dual coefficient circle, and no larger weights. -/
theorem harrisPacketSummandCochainSourceModel_topWeight [FiniteDimensional L W]
    {c : Places → Fin n → ℤ} (hc : ∀ i, Function.Injective (c i)) {v : Vd} (hv : v ≠ 0) {l : ℤ}
    (hline : circleWeightSpace (V := Vd) (Representation.dual (k := ℂ) (G := Circle) (V := ξ)
      (harrisPacketCoefficientCircle D C coeff c)) l = Submodule.span ℂ {v})
    (habove : ∀ m > l, circleWeightSpace (V := Vd) (Representation.dual (k := ℂ) (G := Circle)
      (V := ξ) (harrisPacketCoefficientCircle D C coeff c)) m = ⊥) :
    finrank ℂ (circleWeightSpace (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
        (harrisUnitaryCompactDiagonalCircle d₀ c z))
        (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l)) = 1 ∧
      ∀ k : ℤ, harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l < k →
        circleWeightSpace (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
          (harrisUnitaryCompactDiagonalCircle d₀ c z)) k = ⊥ := by
  let e := harrisCochainExteriorEquiv C (n - 1)
  let e₀ := Fintype.equivFin (Fin (n - 1) ⊕ Fin (n - 1))
  let _ : LinearOrder (Fin (n - 1) ⊕ Fin (n - 1)) := LinearOrder.lift' e₀ e₀.injective
  let b := harrisUnitaryTangentBasis d₀ C.rank_gt_one
  let β : Circle → Module.End ℂ Vd := Representation.dual (k := ℂ) (G := Circle) (V := ξ)
    (harrisPacketCoefficientCircle D C coeff c)
  let wt := harrisUnitaryTangentWeight C.rank_gt_one (c d₀)
  let w (s : Set.powersetCard (Fin (n - 1) ⊕ Fin (n - 1)) (n - 1)) := ∑ i ∈ s.val, wt i
  let α : Circle → Module.End ℂ (Λ'[n - 1]) := fun z =>
    e.conj ((Q).tangentExteriorAction (n - 1) (harrisUnitaryCompactCircle d₀ (c d₀) z))
  have hz : (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
      (harrisUnitaryCompactDiagonalCircle d₀ c z)) = fun z => TensorProduct.map (α z) (β z) := by
    funext z
    exact harrisPacketSummandCochainSourceModel_diagonalCircle D C coeff c (n - 1) z
  have hbound (s : Set.powersetCard (Fin (n - 1) ⊕ Fin (n - 1)) (n - 1)) :
      w s ≤ harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) :=
    harrisUnitaryTangentExterior_basis_weight_le d₀ C.rank_gt_one (c d₀) s
  have hweight (s : Set.powersetCard (Fin (n - 1) ⊕ Fin (n - 1)) (n - 1)) :
      b.exteriorPower (n - 1) s ∈ circleWeightSpace (fun z => (Q).tangentExteriorAction (n - 1)
        (harrisUnitaryCompactCircle d₀ (c d₀) z)) (w s) :=
    exteriorPower_basis_mem_circleWeightSpace b wt
      (harrisUnitaryTangentBasis_mem_circleWeightSpace d₀ C.rank_gt_one (c d₀)) s
  let b' := (b.exteriorPower (n - 1)).map e
  have hweight' (s : Set.powersetCard (Fin (n - 1) ⊕ Fin (n - 1)) (n - 1)) :
      b' s ∈ circleWeightSpace α (w s) := by
    rw [circleWeightSpace_conj]
    exact ⟨_, hweight s, rfl⟩
  refine ⟨?_, fun k hk => ?_⟩
  · have hex := finrank_tensor_circleWeightSpace_top (β := β) b' w hweight' hbound habove
    have ht := finrank_harrisUnitaryTangentExterior_topWeight d₀ C.rank_gt_one (hc d₀) (n - 1)
    rw [ite_eq_left rfl] at ht
    have ht' : finrank ℂ (circleWeightSpace α (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀)))
        = 1 := by
      rw [circleWeightSpace_conj, LinearEquiv.finrank_map_eq]
      exact ht
    have hd : finrank ℂ (circleWeightSpace β l) = 1 := by
      rw [show circleWeightSpace β l = Submodule.span ℂ {v} from hline]
      exact finrank_span_singleton hv
    exact (congrArg (fun γ => finrank ℂ (circleWeightSpace γ
      (harrisUnitaryTangentTopWeight C.rank_gt_one (c d₀) + l))) hz).trans
      (hex.trans ((congrArg₂ Nat.mul ht' hd).trans (Nat.mul_one _)))
  · exact (congrArg (fun γ => circleWeightSpace γ k) hz).trans
      (tensor_circleWeightSpace_eq_bot_of_lt (β := β) b' w hweight' hbound habove hk)

set_option maxHeartbeats 3000000 in
/-- In the coordinate model, the wedge of the positive noncompact root spaces tensored with a
highest weight vector `v` of the dual coefficient is a nonzero simultaneous weight vector for the
diagonal circles, whose weight is the sum of the two weights. -/
theorem exists_harrisPacketSummandCochainSourceModel_vector [FiniteDimensional L W]
    {c : Places → Fin n → ℤ} (hc : Function.Injective (c d₀))
    {v : Vd} {weight : Places → Fin n → ℂ}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
      ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
      (fun i j => (c i j : ℝ)) weight v) :
    ∃ x : (Λ'[n - 1]) ⊗[ℂ] Vd, x ≠ 0 ∧
      ∀ c' : Places → Fin n → ℤ, ∃ k : ℤ,
        (∑ i, ∑ j, (weight i j + if i = d₀ then
          (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) else 0) *
            (c' i j : ℂ)) = (k : ℂ) ∧
        x ∈ circleWeightSpace (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
          (harrisUnitaryCompactDiagonalCircle d₀ c' z)) k := by
  let e₀ := Fintype.equivFin (Fin (n - 1) ⊕ Fin (n - 1))
  let _ : LinearOrder (Fin (n - 1) ⊕ Fin (n - 1)) := LinearOrder.lift' e₀ e₀.injective
  let b := harrisUnitaryTangentBasis d₀ C.rank_gt_one
  let e := harrisCochainExteriorEquiv C (n - 1)
  let s : Set.powersetCard (Fin (n - 1) ⊕ Fin (n - 1)) (n - 1) :=
    ⟨positiveWeightIndices (harrisUnitaryTangentWeight C.rank_gt_one (c d₀)),
      card_positive_tangentWeights C.rank_gt_one hc⟩
  let x := b.exteriorPower (n - 1) s
  refine ⟨e x ⊗ₜ[ℂ] v, TensorMultiplicity.tmul_ne_zero (K := ℂ)
    (fun h => (b.exteriorPower _).ne_zero s (e.injective (h.trans e.map_zero.symm))) hv.1,
    fun c' => ?_⟩
  have hvc' := exists_weight_harrisPacketCoefficientDualCircle_of_highestWeight
    (L := L) (W := W) D C coeff (c := c) (v := v) (weight := weight) hv c'
  obtain ⟨l, hl, hvc⟩ := hvc'
  let r := ∑ i ∈ s.val, harrisUnitaryTangentWeight C.rank_gt_one (c' d₀) i
  have hxr := exteriorPower_basis_mem_circleWeightSpace b
    (harrisUnitaryTangentWeight C.rank_gt_one (c' d₀))
    (harrisUnitaryTangentBasis_mem_circleWeightSpace d₀ C.rank_gt_one (c' d₀)) s
  refine ⟨r + l, ?_, ?_⟩
  · have hs : (∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
        (c' d₀ j : ℂ)) = (r : ℂ) := by
      exact_mod_cast harrisUnitaryPositiveNoncompactRootSum_eval C.rank_gt_one (c d₀) (c' d₀)
    have hadd :
        (∑ i, ∑ j, (if i = d₀ then (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ)
          else 0) * (c' i j : ℂ)) = (r : ℂ) := by
      calc
        _ = ∑ i, if i = d₀ then ∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
          (c' i j : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = d₀
            · simp only [ite_eq_left hi]
            · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero]
        _ = _ := by simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hs
    simp only [add_mul, Finset.sum_add_distrib, hl, hadd, Int.cast_add, add_comm]
  · refine mem_circleWeightSpace.mpr (fun z => ?_)
    let α := (Q).tangentExteriorAction (n - 1) (harrisUnitaryCompactCircle d₀ (c' d₀) z)
    let β := Representation.dual (k := ℂ) (G := Circle) (V := ξ)
      (harrisPacketCoefficientCircle D C coeff c') z
    have hx : α x = (z : ℂ) ^ r • x := mem_circleWeightSpace.mp hxr z
    have hy : β v = (z : ℂ) ^ l • v := mem_circleWeightSpace.mp hvc z
    have hex : e.conj α (e x) = (z : ℂ) ^ r • e x :=
      (congrArg e ((congrArg α (e.symm_apply_apply x)).trans hx)).trans (e.map_smul _ _)
    calc
      _ = TensorProduct.map (e.conj α) β (e x ⊗ₜ[ℂ] v) :=
        congrArg (fun f => f (e x ⊗ₜ[ℂ] v))
          (harrisPacketSummandCochainSourceModel_diagonalCircle D C coeff c' (n - 1) z)
      _ = e.conj α (e x) ⊗ₜ[ℂ] β v := TensorProduct.map_tmul _ _ _ _
      _ = ((z : ℂ) ^ (r + l)) • (e x ⊗ₜ[ℂ] v) := by
        rw [hex, hy]
        exact (TensorProduct.smul_tmul_smul ((z : ℂ) ^ r) ((z : ℂ) ^ l) (e x) v).trans
          (congrArg (fun t : ℂ => t • (e x ⊗ₜ[ℂ] v)) (zpow_add₀ (Circle.coe_ne_zero z) r l).symm)

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
/-- The diagonal unit `E_aa` at `i` is the grading by the indicator of `(i, a)`. -/
theorem harrisCompactGrading_indicator (i : Places) (a : Fin n) :
    harrisCompactGrading d₀ (fun j b => if j = i ∧ b = a then (1 : ℤ) else 0) =
      (⟨harrisUnitaryUnit i a a, harrisUnitaryUnit_diag_mem_compactLie d₀ i a⟩ : 𝔨) := by
  apply Subtype.ext
  refine harrisUnitary_ext_entry fun j p q => ?_
  simp only [harrisUnitaryEntry_apply]
  change (harrisUnitaryGrading (fun j' b => if j' = i ∧ b = a then (1 : ℤ) else 0) : 𝔲).matrices
      j p q = (harrisUnitaryUnit i a a : 𝔲).matrices j p q
  rw [matrices_harrisUnitaryGrading, matrices_harrisUnitaryUnit]
  by_cases hpq : p = q
  · subst hpq
    by_cases h : j = i ∧ p = a
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_left rfl, ite_eq_right h, ite_eq_right]
      · simp
      · rintro ⟨h1, h2, -⟩
        exact h ⟨h1, h2.symm⟩
  · rw [ite_eq_right hpq, ite_eq_right]
    rintro ⟨-, rfl, rfl⟩
    exact hpq rfl


/-- The coordinate model of the compact source differentiated by its compact Lie algebra
action, in the form used for compact highest weight vectors. -/
theorem hasDerivAt_harrisPacketSummandCochainSourceModel' [FiniteDimensional L W] (q : ℕ) :
    ∀ (γ : ℝ → Kc) (X : 𝔲) (hX : X ∈ 𝔨), (Q).IsTangent γ X →
      ∀ (u : _) (Λ : _ →ₗ[ℂ] ℂ),
        HasDerivAt (fun t => Λ (harrisPacketSummandCochainSourceModel D C coeff q (γ t) u))
          (Λ (harrisPacketSummandCochainSourceModelLie D C coeff q ⟨X, hX⟩ u)) 0 :=
  fun _ _ hX hγ u Λ => hasDerivAt_harrisPacketSummandCochainSourceModel D C coeff q hX hγ u Λ



omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem sum_mul_harrisIndicator (μ : Places → Fin n → ℂ) (i : Places) (a : Fin n) :
    (∑ i', ∑ j, μ i' j * (((if i' = i ∧ j = a then 1 else 0 : ℤ)) : ℂ)) = μ i a := by
  rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun j _ => by simp [hi'])
    (by simp)]
  rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (by simp)]
  simp

open SpecialLinearWeights in
set_option maxHeartbeats 3000000 in
/-- A vector of the coordinate model of the compact source that has, for every diagonal circle,
the circle weight given by `μ₀`, in a model with no circle weights above `∑ μ₀ c` for the grading
`c`, is a highest weight vector of weight `μ₀` for the compact Lie algebra. -/
theorem isHarrisCompactHighest_harrisPacketSummandCochainSourceModel [FiniteDimensional L W]
    {c : Places → Fin n → ℤ} {μ₀ : Places → Fin n → ℂ} {m : ℤ}
    (hm : ∑ i, ∑ a, μ₀ i a * (c i a : ℂ) = m) {x}
    (hx : ∀ c' : Places → Fin n → ℤ, ∃ k : ℤ, (∑ i, ∑ j, μ₀ i j * (c' i j : ℂ)) = k ∧
      x ∈ circleWeightSpace (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
        (harrisUnitaryCompactDiagonalCircle d₀ c' z)) k)
    (habove : ∀ k : ℤ, m < k → circleWeightSpace
      (fun z => harrisPacketSummandCochainSourceModel D C coeff (n - 1)
        (harrisUnitaryCompactDiagonalCircle d₀ c z)) k = ⊥) :
    IsHarrisCompactHighest d₀ (harrisPacketSummandCochainSourceModelLie D C coeff (n - 1)) c μ₀ x := by
  let ρL := harrisPacketSummandCochainSourceModelLie D C coeff (n - 1)
  let κm := harrisPacketSummandCochainSourceModel D C coeff (n - 1)
  have hκ := hasDerivAt_harrisPacketSummandCochainSourceModel' D C coeff (n - 1)
  have heig (c' : Places → Fin n → ℤ) : ρL (harrisCompactGrading d₀ c') x =
      (∑ i, ∑ j, μ₀ i j * (c' i j : ℂ)) • x := by
    obtain ⟨k, hk, hxk⟩ := hx c'
    have hcirc := hasCircleDifferential_harrisCompactDiagonalCircle κm ρL hκ c'
    have hmem := (Submodule.ext_iff.mp (hcirc.circleWeightSpace_eq_eigenspace k) x).mp hxk
    rw [Module.End.mem_eigenspace_iff] at hmem
    rw [hmem, hk]
  refine ⟨fun X hpos => ?_, fun X hX => ?_⟩
  · conv_lhs => rw [eq_sum_harrisCompactUnit d₀ X]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨⟨i, a', b⟩, hq⟩ := q
    by_cases hab : c i a' ≤ c i b
    · rw [hpos i a' b hab, zero_smul]
    suffices h : ρL (harrisCompactUnit d₀ ⟨(i, a', b), hq⟩) x = 0 by rw [h, smul_zero]
    have hH : ρL (harrisCompactGrading d₀ c) x = (m : ℂ) • x := by rw [heig c, hm]
    have hbr : ρL (harrisCompactGrading d₀ c) * ρL (harrisCompactUnit d₀ ⟨(i, a', b), hq⟩) -
        ρL (harrisCompactUnit d₀ ⟨(i, a', b), hq⟩) * ρL (harrisCompactGrading d₀ c) =
        ((c i a' - c i b : ℤ) : ℂ) • ρL (harrisCompactUnit d₀ ⟨(i, a', b), hq⟩) := by
      rw [map_lie_eq, lie_harrisCompactGrading_unit, map_smul]
    have hy := eigen_shift hbr hH
    have hk : m < m + (c i a' - c i b) := by
      have : c i b < c i a' := lt_of_not_ge hab
      omega
    have hcirc := hasCircleDifferential_harrisCompactDiagonalCircle κm ρL hκ c
    have hmem := (Submodule.ext_iff.mp (hcirc.circleWeightSpace_eq_eigenspace
      (m + (c i a' - c i b))) (ρL (harrisCompactUnit d₀ ⟨(i, a', b), hq⟩) x)).mpr
      (Module.End.mem_eigenspace_iff.mpr (by rw [hy]; push_cast; ring_nf))
    exact (Submodule.eq_bot_iff _).mp (habove _ hk) _ hmem
  · conv_lhs => rw [eq_sum_harrisCompactDiag d₀ hX]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← harrisCompactGrading_indicator, heig, sum_mul_harrisIndicator, smul_smul, mul_comm]

end Langlands.Shimura.KottwitzReal
