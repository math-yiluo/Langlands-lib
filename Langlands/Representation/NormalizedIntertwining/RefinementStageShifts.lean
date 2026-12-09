import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.Induction.NormalizedProductCharacterTwist
import Langlands.Representation.NormalizedIntertwining.SpehIntegralInStages
import Langlands.Representation.Twist.AlgebraProof

/-! Common determinant shifts of the inner inductions in an ordered refinement. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private abbrev fieldPower (s : ℂ) : letI := T.topology; Induction.SmoothCharacter ℂ F.Carrierˣ :=
  letI := T.topology
  let z := LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos s
  ⟨T.unramifiedCharacter z, T.isOpen_ker_unramifiedCharacter z⟩

private abbrev twistBlock {r : ℕ} (A : letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) (t : ℂ) :=
  letI := T.topology
  SmoothRep.twist (T.determinantComplexPower r t) (T.isOpen_ker_determinantComplexPower r t) A

set_option backward.isDefEq.respectTransparency.types false in
/-- The two ways of applying a determinant shift to a rank-transported
factor have the same action via the canonical linear transport. -/
def rankCastAddShiftEquiv {r r' : ℕ} (h : r = r')
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear r' F.Carrier))
    (s t : ℂ) {u : ℂ} (hu : u = s + t) : letI := T.topology
    (twist (T.determinantComplexPower r t)
      ((h.symm ▸ twistBlock T A s :
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)).representation)).Equiv
      ((h.symm ▸ twistBlock T A u :
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)).representation) := by
  letI := T.topology
  refine Representation.Equiv.mk
    ((FiniteTensor.rankCastLinearEquiv F T h (twistBlock T A s)).symm.trans
      (FiniteTensor.rankCastLinearEquiv F T h (twistBlock T A u))) ?_
  subst u
  cases h
  have hρ : twist (T.determinantComplexPower r t)
      (twist (T.determinantComplexPower r s) A.representation) =
        twist (T.determinantComplexPower r (s + t)) A.representation := by
    rw [twist_twist, ← T.determinantComplexPower_add, add_comm t s]
  intro g
  exact congrArg (fun (ρ : Representation ℂ (GeneralLinear r F.Carrier) A) => ρ g) hρ

variable {N : ℕ} (C B : BlockShape N) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  {J : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uV} T C} {v : Fin C.length → ℂ}
  {s : Fin B.length → ℂ}

local notation "u" => (fun j => v j + s (Sigma.fst (e.symm j)))
local notation "A₀" => orderedRefinementTensorFactors F T C B S e hs (twistedBlocks T C ξ v)

/-- Block maps into the inner inductions at the fixed initial parameters. -/
abbrev FixedRefinementStageMaps :=
  letI := T.topology
  ∀ i, (J i).representation.IntertwiningMap
    (RefinedInductionTensor.blockRepresentations F T B S A₀ i)

variable (f : FixedRefinementStageMaps T C B S e hs (J := J) (ξ := ξ) (v := v))

private abbrev stageFactor (a : (i : Fin B.length) × Fin (S i).length) (t : ℂ) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S a.1).size a.2) F.Carrier) :=
  letI := T.topology
  (hs a).symm ▸ twistBlock T (ξ (e a)) t

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
private def stageAddShiftFactor (i : Fin B.length) (j : Fin (S i).length) :
    letI := T.topology
    (twist (T.determinantComplexPower ((S i).size j) (s i))
      (stageFactor T C B S e hs (ξ := ξ) ⟨i, j⟩ (v (e ⟨i, j⟩))).representation).Equiv
      (stageFactor T C B S e hs (ξ := ξ) ⟨i, j⟩ (u (e ⟨i, j⟩))).representation := by
  letI := T.topology
  exact rankCastAddShiftEquiv T (hs ⟨i, j⟩) (ξ (e ⟨i, j⟩)) (v (e ⟨i, j⟩)) (s i)
    (congrArg (fun a => v (e ⟨i, j⟩) + s a.1) (e.symm_apply_apply ⟨i, j⟩))

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Shift the inner induction by the common determinant character of the
outer block and identify its factors with the fine shifted factors. -/
def shiftedRefinementStageMaps :
    RefinementStageMaps T C B S e hs (π := J) (ξ := ξ) (s := s) (t := u) := by
  letI := T.topology
  intro i
  letI := T.generalLinearTopologicalGroup (B.size i)
  let χ := fieldPower T (s i)
  let e₀ := T.normalizedProductDeterminantTwistEquiv (S i) χ
    (fun j => (stageFactor T C B S e hs (ξ := ξ) ⟨i, j⟩ (v (e ⟨i, j⟩))).representation)
  let e₁ := T.normalizedProductInducedEquiv (S i)
    (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i)
  exact (e₀.trans e₁).toIntertwiningMap.comp
    (twistIntertwining (T.determinantComplexPower (B.size i) (s i)) (f i))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem shiftedRefinementStageMaps_injective
    (hf : ∀ i, Function.Injective (f i)) (i : Fin B.length) :
    Function.Injective (shiftedRefinementStageMaps T C B S e hs (s := s) f i) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (B.size i)
  let χ := fieldPower T (s i)
  let e₀ := T.normalizedProductDeterminantTwistEquiv (S i) χ
    (fun j => (stageFactor T C B S e hs (ξ := ξ) ⟨i, j⟩ (v (e ⟨i, j⟩))).representation)
  let e₁ := T.normalizedProductInducedEquiv (S i)
    (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i)
  exact (e₀.trans e₁).toLinearEquiv.injective.comp (hf i)

local notation "A₁" => orderedRefinementTensorFactors F T C B S e hs (twistedBlocks T C ξ u)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem shiftedRefinementStageMaps_eval_one
    (i : Fin B.length) (z : J i) :
    letI := T.topology
    Induction.eval ((S i).parabolic F.Carrier)
        (RefinedInductionTensor.blockInducingRepresentation F T B S A₁ i)
        (shiftedRefinementStageMaps T C B S e hs (s := s) f i z) 1 =
      PiTensorProduct.map
        (fun j => (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i j).toLinearEquiv.toLinearMap)
        (Induction.eval ((S i).parabolic F.Carrier)
          (RefinedInductionTensor.blockInducingRepresentation F T B S A₀ i) (f i z) 1) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (B.size i)
  let χ := fieldPower T (s i)
  let ρ := fun j => (stageFactor T C B S e hs (ξ := ξ) ⟨i, j⟩ (v (e ⟨i, j⟩))).representation
  let b := PiTensorProduct.map
    (fun j => (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i j).toLinearEquiv.toLinearMap)
  change b (Induction.eval _ _
    (T.normalizedProductDeterminantTwistEquiv (S i) χ ρ (f i z)) 1) =
      b (Induction.eval ((S i).parabolic F.Carrier)
        (RefinedInductionTensor.blockInducingRepresentation F T B S A₀ i) (f i z) 1)
  rw [T.normalizedProductDeterminantTwistEquiv_eval]
  simp only [map_one, Units.val_one, one_smul]
  rfl

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem stageAddShift_regroup (z : BlockTensor T C ξ) :
    letI := T.topology
    let L := PiTensorProduct.map (fun i => PiTensorProduct.map
      (fun j => (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i j).toLinearEquiv.toLinearMap))
    FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ u) z =
      L (FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ v) z) := by
  let := T.topology
  let G₀ := FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ v)
  let G₁ := FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ u)
  let b := fun i j =>
    (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i j).toLinearEquiv
  let L := PiTensorProduct.map (fun i => PiTensorProduct.map (fun j => (b i j).toLinearMap))
  have h : G₁.toLinearMap = L.comp G₀.toLinearMap := by
    ext w
    change G₁ (PiTensorProduct.tprod ℂ w) = L (G₀ (PiTensorProduct.tprod ℂ w))
    simp only [G₁, G₀, L, FiniteTensor.glRefinementLinearEquiv_tprod]
    erw [PiTensorProduct.map_tprod (fun i => PiTensorProduct.map (fun j => (b i j).toLinearMap)) _]
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext i
    erw [PiTensorProduct.map_tprod (fun j => (b i j).toLinearMap) _]
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext j
    let a : (i : Fin B.length) × Fin (S i).length := ⟨i, j⟩
    let R₀ := FiniteTensor.rankCastLinearEquiv F T (hs a) (twistedBlocks T C ξ v (e a))
    let R₁ := FiniteTensor.rankCastLinearEquiv F T (hs a) (twistedBlocks T C ξ u (e a))
    change R₁ (w (e a)) = R₁ (R₀.symm (R₀ (w (e a))))
    rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h z

/-- The fixed coefficient map evaluates each centered block map at the
identity and returns the resulting tensor to the fine block order. -/
def fixedRefinementCoefficientMap : BlockTensor T B J →ₗ[ℂ] BlockTensor T C ξ :=
  letI := T.topology
  (orderedRefinementTensorEvaluation T C B S e hs (twistedBlocks T C ξ v)).comp
    (PiTensorProduct.map (fun i => (f i).toLinearMap))

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The shifted embeddings use the same coefficient map at every
parameter, since the determinant characters are trivial at the identity. -/
theorem shiftedRefinementCoefficientMap_eq (z : BlockTensor T B J) :
    refinementCoefficientMap T C B S e hs (shiftedRefinementStageMaps T C B S e hs (s := s) f) z =
      fixedRefinementCoefficientMap T C B S e hs f z := by
  let := T.topology
  let G₀ := FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ v)
  let G₁ := FiniteTensor.glRefinementLinearEquiv F T C B S e hs (twistedBlocks T C ξ u)
  let b := fun i => PiTensorProduct.map
    (fun j => (stageAddShiftFactor T C B S e hs (ξ := ξ) (v := v) (s := s) i j).toLinearEquiv.toLinearMap)
  let L := PiTensorProduct.map b
  let E₀ := fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S i).parabolic F.Carrier) (RefinedInductionTensor.blockInducingRepresentation F T B S A₀ i) 1
  let E₁ := fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S i).parabolic F.Carrier) (RefinedInductionTensor.blockInducingRepresentation F T B S A₁ i) 1
  let f₀ := fun i => (f i).toLinearMap
  let f₁ := fun i => (shiftedRefinementStageMaps T C B S e hs (s := s) f i).toLinearMap
  change G₁.symm (PiTensorProduct.map E₁ (PiTensorProduct.map f₁ z)) =
    G₀.symm (PiTensorProduct.map E₀ (PiTensorProduct.map f₀ z))
  apply G₁.injective
  rw [LinearEquiv.apply_symm_apply, stageAddShift_regroup T C B S e hs,
    LinearEquiv.apply_symm_apply]
  change _ = L (PiTensorProduct.map E₀ (PiTensorProduct.map f₀ z))
  have hcomp : (PiTensorProduct.map E₁).comp (PiTensorProduct.map f₁) =
      L.comp ((PiTensorProduct.map E₀).comp (PiTensorProduct.map f₀)) := by
    ext w
    change (PiTensorProduct.map E₁) ((PiTensorProduct.map f₁) (PiTensorProduct.tprod ℂ w)) =
      (PiTensorProduct.map b) ((PiTensorProduct.map E₀) ((PiTensorProduct.map f₀)
        (PiTensorProduct.tprod ℂ w)))
    rw [PiTensorProduct.map_tprod f₁ w, PiTensorProduct.map_tprod E₁ _,
      PiTensorProduct.map_tprod f₀ w, PiTensorProduct.map_tprod E₀ _]
    erw [PiTensorProduct.map_tprod b _]
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext i
    exact shiftedRefinementStageMaps_eval_one T C B S e hs (s := s) f i (w i)
  exact DFunLike.congr_fun hcomp z

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Transport the shifted maps and their coefficient identity to any equal
fine parameter. -/
theorem exists_shiftedRefinementStageMaps {q : Fin C.length → ℂ}
    (hq : q = u) (hf : ∀ i, Function.Injective (f i)) :
    ∃ g : RefinementStageMaps T C B S e hs (π := J) (ξ := ξ) (s := s) (t := q),
      (∀ i, Function.Injective (g i)) ∧ ∀ z : BlockTensor T B J,
        refinementCoefficientMap T C B S e hs g z = fixedRefinementCoefficientMap T C B S e hs f z := by
  subst q
  exact ⟨shiftedRefinementStageMaps T C B S e hs (s := s) f,
    shiftedRefinementStageMaps_injective T C B S e hs (s := s) f hf,
    shiftedRefinementCoefficientMap_eq T C B S e hs (s := s) f⟩

end Langlands.NormalizedIntertwining
