import Langlands.BaseChange.Unitary.SimilitudeSplitTorus
import Langlands.BaseChange.Unitary.SimilitudeSplitNorm
import Langlands.BaseChange.Unitary.SimilitudeEtalePadic
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.Global.AdelicFunctoriality.NormReduction
import Langlands.Representation.Unramified.PrincipalSeries

/-! # The norm in split similitude torus coordinates -/

noncomputable section

set_option autoImplicit false

open Langlands.BaseChange Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

omit [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem cyclicNorm_val_of_diagonal {E : Type*} [CommRing E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (g : GeneralLinear n E) (h : Matrix.IsDiag g.val) (l : ℕ) :
    (cyclicNorm σ l g).val =
      Matrix.diagonal (fun i => ∏ j ∈ Finset.range l, (σ ^ j) (g i i)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hσ : (entrywiseAut (σ ^ l) n g).val = Matrix.diagonal (fun i => (σ ^ l) (g i i)) := by
      change g.val.map (σ ^ l) = _
      rw [← h.diagonal_diag, Matrix.diagonal_map (map_zero (σ ^ l))]
      simp only [Matrix.diagonal_apply_eq]
    rw [cyclicNorm_succ, Units.val_mul, ih, hσ, Matrix.diagonal_mul_diagonal]
    simp only [Finset.prod_range_succ]

/-- In the split torus coordinates, the norm applies the scalar determinant norm to
each diagonal unit and to the multiplier. -/
theorem torusEquiv_torusNorm (t : D.upper.T) :
    P.torusEquiv (D.torusNorm t) =
      ((fun i => D.scalarNorm (((D.upperSplitCoefficients P).torusEquiv t).1 i)),
        D.scalarNorm ((D.upperSplitCoefficients P).torusEquiv t).2) := by
  let Q := D.upperSplitCoefficients P
  let : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  apply Prod.ext
  · refine funext fun i => Units.ext ?_
    simp only [P.torusEquiv_fst_val]
    apply (algebraMap F D.extension.L).injective
    have hb := congrArg (fun x : D.upper.G => (Q.groupEquiv x).1.val i i) (D.baseChange_torusNorm t)
    rw [D.splitGroupEquiv_baseChange P, D.splitGroupEquiv_norm_fst P,
      cyclicNorm_val_of_diagonal D.generator _ ((Q.mem_T_iff _).mp t.property),
      Matrix.diagonal_apply_eq, D.cyclic.prod_powers_eq_algebraMap_norm] at hb
    exact hb
  · apply Units.ext
    simp only [P.torusEquiv_snd]
    apply (algebraMap F D.extension.L).injective
    have hb := congrArg (fun x : D.upper.G => (D.upper.multiplier x).val) (D.baseChange_torusNorm t)
    rw [D.norm_multiplier] at hb
    exact hb

variable (A : D.extension.Cycle D.generator D.degree)

/-- The unit in a specified coordinate of the cyclic algebra. -/
abbrev _root_.Langlands.BaseChange.Unitary.UnramifiedEtaleCoordinates.Cycle.unitCoordinate
    {E : UnramifiedEtaleCoordinates F} {σ : E.L ≃ₐ[F] E.L} {l : ℕ} (C : E.Cycle σ l)
    (j : Fin (C.lengthPred + 1)) : E.Lˣ →* (E.B C.index)ˣ :=
  Units.map ((Pi.evalAlgHom F (fun _ : Fin (C.lengthPred + 1) =>
    E.B C.index) j).comp C.coordinates.toAlgHom).toMonoidHom

omit [NeZero n] in
/-- The determinant norm on the cyclic algebra is the product of the field norms
of its cycle coordinates. -/
theorem scalarNorm_eq_cycle_prod (x : D.extension.Lˣ) :
    D.scalarNorm x = ∏ j, Units.map (Algebra.norm F) (A.unitCoordinate j x) := by
  apply Units.ext
  have h := Algebra.norm_eq_of_algEquiv A.coordinates x.val
  rw [Global.AdelicFunctoriality.norm_pi F] at h
  rw [Units.coe_prod]
  exact h.symm

local notation "K" => CharZeroLocalField.padicField F
local notation "L" => A.fieldPadic
local notation "p" => CharZeroLocalField.residueChar F

omit [NeZero n] in
/-- On units of the cyclic algebra, the pullback of a scalar unramified character is
the product of the field characters with uniformizer value raised to the field degree. -/
theorem character_scalarNorm (z : ℂˣ) (x : D.extension.Lˣ) :
    Unramified.character K z (D.scalarNorm x) =
      ∏ j, Unramified.character L (z ^ A.fieldDegree) (A.unitCoordinate j x) := by
  let : Algebra (K).Carrier (L).Carrier := A.fieldAlgebra
  let : IsScalarTower (Padic p) (K).Carrier (L).Carrier := A.isScalarTower_fieldPadic
  let : FiniteDimensional (K).Carrier (L).Carrier :=
    inferInstanceAs (FiniteDimensional F (D.extension.B A.index))
  let : TopologicalSpace (K).Carrier := (K).canonicalTopologicalData.topology
  let ψ : Fˣ →* ℂˣ := (Unramified.character K z).toMonoidHom
  change ψ (D.scalarNorm x) = _
  rw [D.scalarNorm_eq_cycle_prod A, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  let y : (L).Carrierˣ := A.unitCoordinate j x
  change Unramified.character K z (LocalClassField.normUnits (K).Carrier (L).Carrier y) =
    Unramified.character L (z ^ A.fieldDegree) y
  have ho := LocalClassField.ord_normUnits_of_unramified K L
    (K).canonicalTopologicalData (L).canonicalTopologicalData A.fieldPadic_unramified.symm y
  have hdegree : Module.finrank (K).Carrier (L).Carrier = A.fieldDegree := A.cyclic.2.1
  simp only [Unramified.character_apply, ho, hdegree, zpow_mul, zpow_natCast]

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
