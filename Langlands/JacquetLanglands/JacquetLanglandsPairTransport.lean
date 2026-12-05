import Langlands.JacquetLanglands.PairScalarCharacter
import Langlands.JacquetLanglands.RegularPairChange
import Langlands.JacquetLanglands.UnitarizableEssentiallySquareIntegrable
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Two facts on local Jacquet–Langlands pairs

* `IsJacquetLanglandsPair.comp_algEquiv`: a Jacquet–Langlands pair `(π, σ)` with `σ` a
  representation of `D'ˣ` gives the pair `(π, σ ∘ φ)` for an isomorphism `φ : D ≃ₐ[F] D'` of
  central division algebras.
* `IsJacquetLanglandsPair.isSquareIntegrable_of_norm_scalar`: if the scalars act on the division
  member of a pair by complex numbers of absolute value one, the split member is
  square-integrable.

See the paired Markdown. -/

noncomputable section

namespace Langlands.JacquetLanglands

universe u uV uW

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W]
  [Module ℂ W] {π : Representation ℂ (GeneralLinear n F) V}

/-- The topological group isomorphism of unit groups induced by an isomorphism of algebras
with their module topologies. -/
def unitsContinuousMulEquivOfAlgEquiv {D' : Type u} [DivisionRing D'] [Algebra F D']
    [TopologicalSpace D'] [IsModuleTopology F D'] [FiniteDimensional F D'] (φ : D ≃ₐ[F] D') :
    Dˣ ≃ₜ* D'ˣ :=
  let : ContinuousAdd D := IsModuleTopology.toContinuousAdd F D
  let : ContinuousAdd D' := IsModuleTopology.toContinuousAdd F D'
  { toMulEquiv := Units.mapEquiv φ.toMulEquiv
    continuous_toFun := (IsModuleTopology.continuous_of_linearMap φ.toLinearMap).units_map _
    continuous_invFun :=
      (IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap).units_map _ }

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] [FiniteDimensional F D]
  [Algebra.IsCentral F D] in
@[simp]
theorem unitsContinuousMulEquivOfAlgEquiv_apply {D' : Type u} [DivisionRing D'] [Algebra F D']
    [TopologicalSpace D'] [IsModuleTopology F D'] [FiniteDimensional F D'] (φ : D ≃ₐ[F] D')
    (x : Dˣ) : ((unitsContinuousMulEquivOfAlgEquiv φ x : D'ˣ) : D') = φ x :=
  rfl

omit [CharZero F] in
/-- **Change of the division algebra.** A Jacquet–Langlands pair `(π, σ)` for `D'` gives the
pair `(π, σ ∘ φ)` for `D`, for an isomorphism `φ : D ≃ₐ[F] D'`. -/
theorem IsJacquetLanglandsPair.comp_algEquiv {D' : Type u} [DivisionRing D'] [Algebra F D']
    [FiniteDimensional F D'] [Algebra.IsCentral F D'] [TopologicalSpace D']
    [IsModuleTopology F D'] (φ : D ≃ₐ[F] D') {σ : Representation ℂ D'ˣ W}
    (h : IsJacquetLanglandsPair F D' n π σ) :
    IsJacquetLanglandsPair F D n π
      (σ.comp (unitsContinuousMulEquivOfAlgEquiv φ).toMonoidHom) := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := units_isTopologicalGroup F D'
  have := units_t2Space F D'
  have := units_locallyCompactSpace F D'
  have := units_totallyDisconnectedSpace F D'
  obtain ⟨hdim, hirr, hess, hirr', hρ, hρ', hc⟩ := h
  let e := unitsContinuousMulEquivOfAlgEquiv φ
  have hσ := isAdmissible_comp_continuousMulEquiv σ e hρ'
  refine ⟨φ.toLinearEquiv.finrank_eq.trans hdim, hirr, hess,
    (isIrreducible_comp_continuousMulEquiv_iff σ e).mpr hirr', hρ, hσ, fun g g' hg => ?_⟩
  have hg' : Corresponds F D' g (e g') := by
    have := Corresponds.map_ringEquiv (RingEquiv.refl F) φ.toRingEquiv
      (fun a => φ.commutes a) hg
    have hmap : Matrix.GeneralLinearGroup.map (RingEquiv.refl F).toRingHom g = g := by
      ext i j
      rfl
    rw [hmap] at this
    exact this
  obtain ⟨c, hcg, hcg'⟩ := hc g (e g') hg'
  exact ⟨c, hcg, (hasCharacterValue_comp_continuousMulEquiv_iff e σ hρ' hσ g' c).mpr hcg'⟩

variable [IsTopologicalRing D] {τ : Representation ℂ Dˣ W}

/-- **Square integrability from a unitary scalar action.** If the scalars of `Dˣ` act on the
division member `τ` of a Jacquet–Langlands pair `(π, τ)` by complex numbers of absolute value
one, then `π` is square-integrable. -/
theorem IsJacquetLanglandsPair.isSquareIntegrable_of_norm_scalar (hn : 0 < n)
    (h : IsJacquetLanglandsPair F D n π τ)
    (hτu : ∀ (a : Fˣ) (c : ℂ) (w : W), w ≠ 0 →
      τ (Units.map (algebraMap F D : F →* D) a) w = c • w → ‖c‖ = 1) :
    IsSquareIntegrable π := by
  classical
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  obtain ⟨χ, hχlc, hχ⟩ :=
    (admissibleSchur_centralCharacter π h.isAdmissible h.isIrreducible).exists
  obtain ⟨χ', -, hχ'⟩ :=
    (admissibleSchur_centralCharacter τ h.isAdmissible_right h.isIrreducible_right).exists
  let := h.isIrreducible_right
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) τ.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let := h.isIrreducible
  let : Nontrivial V :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  have hnorm : ∀ a : Fˣ, ‖(χ (GeneralLinear.scalarToCenter a) : ℂ)‖ = 1 := by
    intro a
    rw [h.scalarCharacter_eq hχ hχ' a]
    exact hτu a _ w hw (hχ' (divisionScalarCenter F D a) w)
  let c : UnitaryCentralCharacter π :=
    { character := χ
      isOpen_ker := hχlc.isOpen_fiber 1
      norm_eq_one := fun z => by
        have hz : (z : GeneralLinear n F) ∈ (Matrix.GeneralLinearGroup.scalar (Fin n) :
            Fˣ →* GeneralLinear n F).range := by
          rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
          exact z.2
        obtain ⟨a, ha⟩ := hz
        have hza : GeneralLinear.scalarToCenter a = z := Subtype.ext ha
        rw [← hza]
        exact hnorm a
      acts := hχ }
  exact h.isEssentiallySquareIntegrable.isSquareIntegrable_of_unitaryCentralCharacter hn c

end Langlands.JacquetLanglands
