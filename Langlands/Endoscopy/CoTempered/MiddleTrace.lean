import Langlands.Endoscopy.CoTempered.MiddleEuler
import Langlands.Endoscopy.Parameter.WeilParity
import Langlands.LocalFactor.CommonClosureIntermediateWeil

/-! # Character comparison for the three rows of the middle induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MiddleTrace
open Parameter Parameter.LocalKind Langlands.Weil.Local Matrix MiddleEuler
open Langlands.LocalFactor CommonClosure
universe u t

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {n a r : ℕ} {ε : ℂ}
local notation "K" => E.asPadicField (p := p)
local notation "W" => weilSubgroup F E

abbrev datum (lift : Option (QuadraticWeilLift F E)) : ConjugationData (ASource nonarchimedean W) :=
  match lift with
  | none => ConjugationData.untwisted _
  | some q => q.aData

private def action (lift : Option (QuadraticWeilLift F E)) : W ≃* W :=
  match lift with
  | none => MulEquiv.refl _
  | some q => q.action

private def transport (lift : Option (QuadraticWeilLift F E)) :
    localWeilGroup K ≃* localWeilGroup K :=
  let e := (standaloneWeilEquiv F E).toMulEquiv
  e.trans ((action lift).trans e.symm)

private theorem transport_eq (lift : Option (QuadraticWeilLift F E)) (w : localWeilGroup K) :
    standaloneWeilEquiv F E (transport lift w) = action lift (standaloneWeilEquiv F E w) :=
  (standaloneWeilEquiv F E).apply_symm_apply _

private theorem degree (lift : Option (QuadraticWeilLift F E)) (w : localWeilGroup K) :
    localDegree K (transport lift w) = localDegree K w := by
  have he (g : W) : CommonClosureWeilDeligne.normCharacter F E (action lift g) =
      CommonClosureWeilDeligne.normCharacter F E g := by
    cases lift with
    | none => rfl
    | some q => exact q.norm_action g
  have hd := standaloneWeilEquiv_degree F E (transport lift w)
  rw [transport_eq, CommonClosureWeilDeligne.degree_eq_of_normCharacter_eq F E (he _),
    standaloneWeilEquiv_degree] at hd
  change localDegreeInt K (transport lift w) = localDegreeInt K w
  exact mul_left_cancel₀ (by exact_mod_cast (extensionResidueDegree_pos F K
    (intermediateEmbedding F E)).ne') hd.symm

private theorem trace_dual {Γ : Type*} [Group Γ] {ρ : Γ →* ComplexGL n}
    {D : ConjugationData Γ} (h : HasParity D ρ ε) (z : Γ) :
    trace (ρ z).val = trace (ρ (D.c z)⁻¹).val := by
  obtain ⟨B,hB,_⟩ := h.2
  obtain ⟨A,hA⟩ := (conjugateDualityPairing Γ D n ρ).mpr ⟨B,hB⟩
  rw [← trace_units_conj A, hA, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
    trace_transpose, map_inv]

abbrev summand (Y : ARep nonarchimedean W n) (w : localWeilGroup K) (b : SL₂) :=
  trace ((associatedArtinRep Y).val (standaloneWeilEquiv F E w,b)).val

private theorem symmetric (lift : Option (QuadraticWeilLift F E))
    {Y : ARep nonarchimedean W n} (h : HasParity (datum lift) Y.val ε) (w : localWeilGroup K) :
    summand Y w 1 = summand Y (transport lift w)⁻¹ 1 := by
  let g := standaloneWeilEquiv F E w
  let D := (artinNorm F E).diagonal
  have he : (datum lift).c ((g,(1:SL₂)),D g) = ((action lift g,1),D (action lift g)) := by
    cases lift with
    | none => rfl
    | some q => exact Prod.ext rfl (q.diagonal_action g).symm
  change trace (Y.val ((g,1),D g)).val =
    trace (Y.val ((standaloneWeilEquiv F E (transport lift w)⁻¹,1),
      D (standaloneWeilEquiv F E (transport lift w)⁻¹))).val
  rw [trace_dual h, he, map_inv (standaloneWeilEquiv F E), transport_eq, map_inv D]
  simp only [Prod.inv_mk, inv_one, g]

private theorem swapped (lift : Option (QuadraticWeilLift F E))
    {Y : ARep nonarchimedean W n} (h : HasParity (datum lift) Y.val ε) :
    HasParity (datum lift) (swapRep Y).val ε := by
  cases lift with
  | some q => exact q.swap_hasParity Y h
  | none =>
    obtain ⟨hε,B,⟨hB,hi⟩,ht⟩ := h
    refine ⟨hε,B,⟨hB,?_⟩,ht⟩
    rintro ⟨⟨w,b⟩,c⟩ x y
    exact hi ((w,c),b) x y

private theorem tempered {Y : ARep nonarchimedean W n} (h : TemperedA Y)
    (w : localWeilGroup K) (b : SL₂) :
    summand (swapRep Y) w b = summand (swapRep Y) w 1 := by
  let z := (standaloneWeilEquiv F E w, (artinNorm F E).diagonal (standaloneWeilEquiv F E w))
  change trace (Y.val (z,b)).val = trace (Y.val (z,1)).val
  rw [show (z,b) = (z,(1:SL₂)) * (1,b) by simp, map_mul, h b, mul_one]

private theorem plane_trace {Y : ARep nonarchimedean W n} (hY : MixedOperators.Shape Y)
    (w : localWeilGroup K) (b : SL₂) :
    summand (swapRep Y) w b = summand (swapRep hY.base) w b * trace (b : Matrix (Fin 2) (Fin 2) ℂ) :=
  hY.trace (standaloneWeilEquiv F E w) ((artinNorm F E).diagonal (standaloneWeilEquiv F E w)) b

private theorem trace_sl_inv (b : SL₂) :
    trace (b⁻¹ : SL₂).val = trace b.val := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  simp [trace, diag, Fin.sum_univ_two, add_comm]

abbrev pair (R : Param K r) (P : Param K a) := tensorL (dualL R) P

/-- The base row and complement give a reciprocal polynomial. Replacing the base
row by the distinguished row multiplies the spectral argument by the half-norm. -/
theorem comparison (lift : Option (QuadraticWeilLift F E))
    {Y : ARep nonarchimedean W n} (hY : MixedOperators.Shape Y)
    {m : ℕ} {d : Fin m → ℕ} (Z : ∀ j, ARep nonarchimedean W (d j))
    (hy : HasParity (datum lift) Y.val ε) (hz : ∀ j, HasParity (datum lift) (Z j).val ε)
    (ht : ∀ j, TemperedA (Z j)) {b : ℕ} (h₀ : r + r = b)
    (R : Param K r) (P : Param K a) (Q : Param K b)
    (hR : ∀ w v, tr R w v = summand (swapRep hY.base) w v)
    (hP : ∀ w v, tr P w v = ∑ j, summand (swapRep (Z j)) w v)
    (hQ : ∀ w v, tr Q w v = summand (swapRep Y) w v) :
    (∀ z, (poly.{u,t} (pair Q P)).eval z = (poly.{u,t} (pair R P)).eval (half K * z)) ∧
    ∃ (d : ℕ) (k : ℂ), k ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      (poly.{u,t} (pair R P)).eval z = k * (-z)^d * (poly.{u,t} (pair R P)).eval z⁻¹ := by
  have h (w v) : tr (pair R P) w v = tr (pair R P) w 1 := by
    simp only [pair, tr_tensor, tr_dual, hR, hP, inv_one]
    rw [tempered hY.tempered _ v⁻¹]
    congr 1
    exact Finset.sum_congr rfl fun j _ => tempered (ht j) w v
  constructor
  · refine shift _ _ h ?_ ?_
    · rw [← h₀, add_mul, mul_two]
    · intro w v
      simp only [pair, tr_tensor, tr_dual, hQ, plane_trace hY, hR, trace_sl_inv]
      ring
  · refine reciprocal _ h (transport lift) (degree lift) ?_
    intro w
    have hr := symmetric lift (Y := swapRep hY.base) (shapeParity lift Y hy hY) w⁻¹
    rw [map_inv, inv_inv] at hr
    simp only [pair, tr_tensor, tr_dual, hR, hP, inv_one, inv_inv]
    rw [hr]
    congr 1
    exact Finset.sum_congr rfl fun j _ => symmetric lift (swapped lift (hz j)) w

end Langlands.Endoscopy.CoTempered.MiddleTrace
