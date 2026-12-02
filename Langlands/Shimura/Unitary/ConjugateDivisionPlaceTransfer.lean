import Langlands.Global.AdelicGLTransport
import Langlands.Shimura.Unitary.DivisionInvolutionRegularPair
import Langlands.Shimura.Unitary.DivisionInvolutionCharacter
import Langlands.Shimura.Unitary.DivisionLocalInvolutionTransfer

/-! # Clozel's involution at two conjugate division places -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory NumberField MulOpposite
open Langlands.CentralSimple Langlands.JacquetLanglands Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteAlgebraUnits.SemilinearInvolution

variable {E A R S : Type} [Field E] [Ring A] [Algebra E A]
  [CommRing R] [CommRing S] [Algebra E R] [Algebra E S]
  (σ : SemilinearInvolution E A) (c : R ≃+* S) (hc : σ.IsConjCompatible c.toRingHom)

/-- Scalar extension of an anti-involution, as a ring equivalence to the
opposite of the algebra over the new scalars. -/
def tensorAntiEquiv : R ⊗[E] A ≃+* (S ⊗[E] A)ᵐᵒᵖ where
  toFun x := op (σ.tensorMap c.toRingHom hc x)
  invFun y := σ.tensorMap c.symm.toRingHom (σ.isConjCompatible_symm hc) (unop y)
  left_inv := σ.tensorMap_tensorMap hc (σ.isConjCompatible_symm hc) c.symm_apply_apply
  right_inv y := congrArg op
    (σ.tensorMap_tensorMap (σ.isConjCompatible_symm hc) hc c.apply_symm_apply (unop y))
  map_mul' x y := congrArg op (σ.tensorMap_mul hc x y)
  map_add' x y := congrArg op (map_add (σ.tensorMap c.toRingHom hc) x y)

theorem tensorAntiEquiv_apply_algebraMap (s : R) :
    σ.tensorAntiEquiv c hc (algebraMap R (R ⊗[E] A) s) =
      op (algebraMap S (S ⊗[E] A) (c s)) := by
  change op (σ.tensorMap c.toRingHom hc (s ⊗ₜ[E] (1 : A))) =
    op (c s ⊗ₜ[E] (1 : A))
  rw [tensorMap_tmul]
  exact congrArg (fun a : A => op (c s ⊗ₜ[E] a)) σ.map_one

end Langlands.GroupScheme.FiniteAlgebraUnits.SemilinearInvolution

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E₀ E A (r + 1)) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "R[" p "]" => FiniteCompletion E p
local notation "B[" p "]" => CompletedAlgebra E A p

private def continuousDivisionChart (p : Langlands.Global.FinitePlace E) {Δ : Type}
    [Ring Δ] [Algebra R[p] Δ] [TopologicalSpace Δ] [IsModuleTopology R[p] Δ]
    (s : B[p] ≃ₐ[R[p]] Δ) :
    PlaceGroupPoints E Gd (.inr p) ≃ₜ* Δˣ :=
  let : TopologicalSpace B[p] := moduleTopology R[p] _
  let : IsModuleTopology R[p] B[p] := ⟨rfl⟩
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := R[p]) (Module.finBasis E A)).trans
    (factorUnitsAlgEquiv s)

/-- The two division-side constituents of local Jacquet–Langlands match
after pulling back by the local component of Clozel's involution. -/
def ConjugateDivisionPlaceTransferStatement
    (p : Langlands.Global.FinitePlace E) {Xp Xq Yp Yq : ModuleCat.{0} ℂ}
    (πp : Representation ℂ (FiniteLocalGL E (r + 1) p) Xp)
    (πq : Representation ℂ (FiniteLocalGL E (r + 1) (conjFinitePlace E₀ p)) Xq)
    (τp : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) Yp)
    (τq : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) Yq) : Prop :=
  IsDivisionLocalTransfer (A := A) p Xp πp Yp τp →
  IsDivisionLocalTransfer (A := A) (conjFinitePlace E₀ p) Xq πq Yq τq →
  Nonempty (Representation.Equiv
      (πp.comp (Matrix.GeneralLinearGroup.map
        (finiteCompletionEquiv (cmConjugation E₀ E).toRingEquiv p).toRingHom))
      (πq.comp (GeneralLinear.inverseTranspose (r + 1)
        R[conjFinitePlace E₀ p]).toMonoidHom)) →
  Nonempty (Representation.Equiv (τp.comp (divisionLocalInvolution D p).toMonoidHom) τq)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
set_option maxRecDepth 8192 in
/-- Transport the local character identity in the two division charts and apply
linear independence of traces on the regular units. -/
theorem nonempty_equiv_comp_divisionLocalInvolution_of_divisionTransfer
    (p : Langlands.Global.FinitePlace E) {Xp Xq Yp Yq : ModuleCat.{0} ℂ}
    (πp : Representation ℂ (FiniteLocalGL E (r + 1) p) Xp)
    (πq : Representation ℂ (FiniteLocalGL E (r + 1) (conjFinitePlace E₀ p)) Xq)
    (τp : Representation ℂ (PlaceGroupPoints E Gd (.inr p)) Yp)
    (τq : Representation ℂ (PlaceGroupPoints E Gd (.inr (conjFinitePlace E₀ p))) Yq) :
    ConjugateDivisionPlaceTransferStatement D p πp πq τp τq := by
  intro hp hq hπ
  let q := conjFinitePlace E₀ p
  obtain ⟨Δp, idp, iap, ifp, icp, sp, hp⟩ := hp
  obtain ⟨Δq, idq, iaq, ifq, icq, sq, hq⟩ := hq
  let : DivisionRing Δp := idp
  let : DivisionRing Δq := idq
  let : Algebra R[p] Δp := iap
  let : Algebra R[q] Δq := iaq
  let : FiniteDimensional R[p] Δp := ifp
  let : FiniteDimensional R[q] Δq := ifq
  let : Algebra.IsCentral R[p] Δp := icp
  let : Algebra.IsCentral R[q] Δq := icq
  let : TopologicalSpace Δp := moduleTopology R[p] _
  let : TopologicalSpace Δq := moduleTopology R[q] _
  let : IsModuleTopology R[p] Δp := ⟨rfl⟩
  let : IsModuleTopology R[q] Δq := ⟨rfl⟩
  let : ValuativeRel R[p] := (CompletionPadic.topologicalData p).valuativeRel
  let : ValuativeRel R[q] := (CompletionPadic.topologicalData q).valuativeRel
  let : IsNonarchimedeanLocalField R[p] := (CompletionPadic.topologicalData p).localField
  let : IsNonarchimedeanLocalField R[q] := (CompletionPadic.topologicalData q).localField
  let : CharZero R[q] := Algebra.charZero_of_charZero E _
  let c := (cmConjugation E₀ E).toRingEquiv
  let κ : R[q] ≃+* R[p] := finiteCompletionEquiv c p
  let σ := semilinearInvolution D
  let hκ : σ.IsConjCompatible κ.toRingHom := isConjCompatible_finiteCompletionEquiv D p
  let θ := σ.pointsContinuousEquiv (Module.finBasis E A) κ hκ
    (continuous_finiteCompletionEquiv c p) (continuous_finiteCompletionEquiv_symm c p)
  let ep := continuousDivisionChart p sp
  let eq := continuousDivisionChart q sq
  let d := eq.symm.trans (θ.trans ep)
  let πD := τp.comp ep.symm.toMonoidHom
  let πD' := τq.comp eq.symm.toMonoidHom
  have hP : IsJacquetLanglandsPair R[p] Δp (r + 1) πp πD := hp
  have hQ : IsJacquetLanglandsPair R[q] Δq (r + 1) πq πD' := hq
  let a := sq.symm.toRingEquiv.trans
    ((σ.tensorAntiEquiv κ hκ).trans sp.toRingEquiv.op)
  have ha (s : R[q]) : a (algebraMap R[q] Δq s) = algebraMap R[p] Δpᵐᵒᵖ (κ s) := by
    change sp.toRingEquiv.op
      (σ.tensorAntiEquiv κ hκ (sq.symm (algebraMap R[q] Δq s))) = _
    rw [sq.symm.commutes, σ.tensorAntiEquiv_apply_algebraMap]
    exact congrArg op (sp.commutes (κ s))
  have hd (x : Δqˣ) : d x = inverseAntiUnits a x := by
    apply Units.ext
    let b := Module.finBasis E A
    let eq₀ := FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of E R[q])
    let ep₀ := FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of E R[p])
    have hq₀ : eq₀ (eq.symm x) = Units.mapEquiv sq.symm.toRingEquiv.toMulEquiv x :=
      eq₀.apply_symm_apply _
    have hp₀ : ep₀ (σ.pointsEquiv b κ hκ (eq.symm x)) =
        FiniteAlgebraUnits.SemilinearInvolution.unitsHom hκ (eq₀ (eq.symm x)) :=
      σ.affinePointsEquiv_pointsEquiv b κ hκ (eq.symm x)
    change sp (ep₀ (σ.pointsEquiv b κ hκ (eq.symm x))).val = unop (a ↑(x⁻¹))
    rw [hp₀, hq₀]
    rfl
  let m := (GeneralLinear.inverseTransposeContinuous (r + 1) R[q]).trans
    (AdelicGLTransport.localEquiv (r + 1) c p)
  have hm (g : FiniteLocalGL E (r + 1) q) :
      m g = Matrix.GeneralLinearGroup.map κ.toRingHom
        (GeneralLinear.inverseTranspose (r + 1) R[q] g) := rfl
  obtain ⟨Φ⟩ := hπ
  have Φ' : Representation.Equiv (πp.comp m.toMonoidHom) πq :=
    Representation.Equiv.mk Φ.toLinearEquiv fun g => LinearMap.ext fun v => by
      have h := representationEquiv_apply_apply Φ (GeneralLinear.inverseTranspose (r + 1) R[q] g) v
      change Φ (πp (m g) v) =
        πq (GeneralLinear.inverseTranspose (r + 1) R[q]
          (GeneralLinear.inverseTranspose (r + 1) R[q] g)) (Φ v) at h
      change Φ (πp (m g) v) = πq g (Φ v)
      simpa only [GeneralLinear.inverseTranspose_involutive] using h
  have hdim : reducedDegree R[q] Δq = reducedDegree R[p] Δp :=
    (reducedDegree_eq_of_finrank hQ.finrank_eq).trans (reducedDegree_eq_of_finrank hP.finrank_eq).symm
  obtain ⟨Ψ⟩ := nonempty_equiv_division_comp_of_matches hQ hP m d
    (fun g x hx => by
      rw [hm, hd]
      exact hx.inverseTranspose_inverseAntiUnits κ a ha hdim) Φ'
  refine ⟨Representation.Equiv.mk Ψ.toLinearEquiv fun g => LinearMap.ext fun v => ?_⟩
  have h := representationEquiv_apply_apply Ψ (eq g) v
  have hep : ep.symm (d (eq g)) = θ g := by
    change ep.symm (ep (θ (eq.symm (eq g)))) = θ g
    rw [ep.symm_apply_apply, eq.symm_apply_apply]
  change Ψ (τp (ep.symm (d (eq g))) v) = τq (eq.symm (eq g)) (Ψ v) at h
  rw [hep, eq.symm_apply_apply] at h
  change Ψ (τp (θ g) v) = τq g (Ψ v)
  exact h

end Langlands.Shimura.HarrisClozel
