import Langlands.Algebra.ReducedCharpolyRegularElements
import Langlands.BruhatTits.Parabolic.ProperPointCompactnessAdapter
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.BaseChange.PseudoCoefficient
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.ScalarCenters
import Langlands.JacquetLanglands.Relation

/-! # The scalar characters of a local Jacquet–Langlands pair -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.CentralSimple Langlands.BaseChange _root_.Topology Filter

universe u uV uW

variable (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]

/-- Every nonempty open subset of the division group contains a regular unit.
In basis coordinates this is the nonvanishing of the discriminant polynomial. -/
theorem dense_regularDivisionUnits : Dense {x : Dˣ | IsRegular F D x} := by
  let : T2Space F := BruhatTits.localField_t2Space F
  let hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := D)
  have hinf (x : F) (U : Set F) (hU : IsOpen U) (hx : x ∈ U) : U.Infinite := by
    let : (𝓝[≠] x).NeBot := ⟨fun h => BruhatTits.localField_not_discreteTopology F (by
      have hx₀ := (isOpen_singleton_iff_punctured_nhds x).mpr h
      apply discreteTopology_iff_isOpen_singleton_zero.mpr
      convert hx₀.preimage (continuous_id.add_const x) using 1
      ext y
      simp)⟩
    exact infinite_of_mem_nhds x (hU.mem_nhds hx)
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  let b := (Module.finBasis F D).reindex (Equiv.ulift.{u}.symm)
  let e := coordinateHomeomorph F D b
  let V := e.symm ⁻¹' (Units.val '' U)
  have hV : IsOpen V := (hval.isOpenMap U hU).preimage e.symm.continuous
  have hxV : e (x : D) ∈ V := ⟨x, hx, (e.symm_apply_apply (x : D)).symm⟩
  obtain ⟨S, hS, hSV⟩ := isOpen_pi_iff'.mp hV _ hxV
  obtain ⟨c, hc, hreg⟩ := CentralSimple.exists_separable_reducedCharpoly_in_basis_box b S
    (fun i => hinf (e (x : D) i) (S i) (hS i).1 (hS i).2)
  obtain ⟨y, hy, hyc⟩ := hSV (show c ∈ Set.pi Set.univ S from fun i _ => hc i)
  refine ⟨y, hy, ?_⟩
  change (reducedCharpoly F D (y : D)).Separable
  rw [hyc]
  change (reducedCharpoly F D (b.equivFun.symm c)).Separable
  rwa [Module.Basis.equivFun_symm_apply]

variable {F D} [IsTopologicalRing D] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GeneralLinear n F) V} {τ : Representation ℂ Dˣ W}

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- The central characters of a pair agree on both images of the scalar units. -/
theorem IsJacquetLanglandsPair.scalarCharacter_eq (h : IsJacquetLanglandsPair F D n π τ)
    {χ : Subgroup.center (GeneralLinear n F) →* ℂˣ} {χ' : Subgroup.center Dˣ →* ℂˣ}
    (hχ : HasCentralCharacterRep π χ) (hχ' : HasCentralCharacterRep τ χ') (a : Fˣ) :
    χ (GeneralLinear.scalarToCenter a) = χ' (divisionScalarCenter F D a) := by
  classical
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : TotallyDisconnectedSpace Dˣ := units_totallyDisconnectedSpace F D
  let : FiniteDimensional ℂ W :=
    irreducibleDivisionUnitsFiniteDimensional F D τ h.isAdmissible_right.1 h.isIrreducible_right
  let : τ.IsIrreducible := h.isIrreducible_right
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) τ.asModule
  let b := Module.finBasis ℂ W
  let U := ⋂ i, {x : Dˣ | τ x (b i) = b i}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    (Hecke.orbitMap_locallyConstant τ (h.isAdmissible_right.1 (b i))).isOpen_fiber _
  have h1 : (1 : Dˣ) ∈ U := by simp [U]
  obtain ⟨x, hx, hxreg⟩ := (dense_iff_inter_open.mp (dense_regularDivisionUnits F D)) _ hU ⟨_, h1⟩
  have hxid : τ x = 1 := b.ext fun i => Set.mem_iInter.mp hx i
  have htx : LinearMap.trace ℂ W (τ x) ≠ 0 := by
    rw [hxid, LinearMap.trace_one]
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'
  have hd : reducedDegree F D = n := Nat.mul_self_inj.mp
    ((finrank_eq_reducedDegree_mul_self F D).symm.trans (by rw [h.finrank_eq, sq]))
  have hExist : ∃ g : GeneralLinear n F, Corresponds F D g x :=
    hd ▸ exists_corresponds F D x hxreg
  obtain ⟨g, hg⟩ := hExist
  obtain ⟨_, _, hvalue⟩ := h.2.2.2.2
  obtain ⟨θ, hθ, _⟩ := hvalue g x hg
  have hxval := hasCharacterValue_trace τ h.isAdmissible_right x
  have hv := h.character_eq hg hθ hxval
  have hmul := h.character_eq (hg.scalar_mul a)
    (hasCharacterValue_mul_left_of_scalar hθ (hχ (GeneralLinear.scalarToCenter a)))
    (hasCharacterValue_mul_left_of_scalar hxval (hχ' (divisionScalarCenter F D a)))
  rw [hv] at hmul
  apply Units.ext
  apply mul_right_cancel₀ htx
  apply mul_left_cancel₀ (pow_ne_zero (n - 1) (neg_ne_zero.mpr (one_ne_zero (α := ℂ))))
  calc
    (-1) ^ (n - 1) * ((χ (GeneralLinear.scalarToCenter a) : ℂ) * LinearMap.trace ℂ W (τ x)) =
        (χ (GeneralLinear.scalarToCenter a) : ℂ) * ((-1) ^ (n - 1) * LinearMap.trace ℂ W (τ x)) := by ring
    _ = _ := hmul

end Langlands.JacquetLanglands
