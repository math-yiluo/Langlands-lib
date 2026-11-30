import Langlands.BushnellKutzko.BetaExtensionDeterminant
import Langlands.BushnellKutzko.LatticeChainOrderIndex
import Langlands.BushnellKutzko.PrincipalChainResidueDegree
import Langlands.BushnellKutzko.RelativeSplittingBlocks
import Langlands.BushnellKutzko.SplitTypeJacquet.ProductQuotient
import Langlands.BushnellKutzko.ZeroDepthCharacterStepConstruction

/-! # The layer quotient of a principal simple stratum -/

noncomputable section

open IsLocalRing ValuativeRel
open scoped BigOperators

namespace Langlands.BushnellKutzko

universe uF uV uE

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

/-- All layers of the relative chain of a principal order have the same residue dimension. -/
theorem LatticeChain.exists_subfieldLayerBases_of_principalOrder (L : LatticeChain 𝒪[F] F V)
    (hP : IsPrincipalOrder L.order) (E : Type uE) [Field E] [Algebra F E] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional F E] [IsDiscreteValuationRing (subfieldIntegers F E)]
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    let C := L.subfieldChain E hE
    let k := ResidueField (subfieldIntegers F E)
    Nonempty (∀ i : Fin C.period,
      Module.Basis (Fin (Module.finrank k (C.Layer 0))) k (C.Layer (i : ℕ))) := by
  classical
  dsimp only
  let C := L.subfieldChain E hE
  let k := ResidueField (subfieldIntegers F E)
  let : Finite k := L.finite_subfieldResidueField E
  obtain ⟨L', horder, hprincipal⟩ := hP
  obtain ⟨s, hs⟩ := LatticeChain.exists_indexShift_of_order_eq horder
  have hindex (i : ℤ) : Nat.card (C.Layer i) = Nat.card (C.Layer 0) := by
    rw [C.natCard_interval_eq_relIndex i (i + 1), C.natCard_interval_eq_relIndex 0 (0 + 1)]
    change (L.lattice (i + 1)).toAddSubgroup.relIndex (L.lattice i).toAddSubgroup =
      (L.lattice (0 + 1)).toAddSubgroup.relIndex (L.lattice 0).toAddSubgroup
    rw [hs, hs, hs, hs, add_right_comm i 1 s, add_right_comm (0 : ℤ) 1 s]
    exact hprincipal (i + s) (0 + s)
  refine ⟨fun i => ?_⟩
  let := C.finite_layer (i : ℕ)
  let := C.finite_layer 0
  have hdim : Module.finrank k (C.Layer (i : ℕ)) = Module.finrank k (C.Layer 0) := by
    apply Nat.pow_right_injective (Finite.one_lt_card (α := k))
    simpa only [← Module.natCard_eq_pow_finrank (K := k)] using hindex (i : ℕ)
  exact (Module.finBasis k (C.Layer (i : ℕ))).reindex (finCongr hdim)

local notation "G" => (Module.End F V)ˣ
local notation "U[" S "]" => relativeUnitFiltration (Stratum.chain S) (Stratum.b S) 0
local notation "J[" S "," q "]" => simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q)
local notation "J₁[" S "," q "]" => simpleJGroup (Stratum.chain S) (Stratum.n S) (Stratum.b S)
  (Stratum.DefiningSequenceChoice.tail q) 1
local notation "ι[" S "," q "]" => Subgroup.inclusion
  (relativeUnitFiltration_le_simpleJ (Stratum.chain S) (Stratum.n S) (Stratum.b S)
    (Stratum.DefiningSequenceChoice.tail q))

set_option maxHeartbeats 1000000 in
/-- The relative layer action extends to `J` with kernel `J¹`. -/
theorem exists_simpleJ_layerReduction (S : Stratum 𝒪[F] F V) (hr : S.r = 0)
    (hS : S.IsSimple) (q : S.DefiningSequenceChoice) :
    let E := elementAlgebra S.b
    letI := hS.1.1.fst.toField
    letI := S.chain.finiteDimensional_subfield E
    letI := subfieldIntegers_isDiscreteValuationRing F E
    let C := S.chain.subfieldChain E hS.1.1.snd
    let k := ResidueField (subfieldIntegers F E)
    ∀ {f : ℕ} (b : ∀ i : Fin C.period, Module.Basis (Fin f) k (C.Layer (i : ℕ))),
      ∃ red : J[S,q] →* (Fin C.period → GeneralLinear f k), Function.Surjective red ∧
        IsLayerReduction C U[S] (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
          hu.2 i hv) b (red.comp ι[S,q]) ∧
        (∀ j : J[S,q], red j = 1 ↔ j.val ∈ J₁[S,q]) := by
  classical
  dsimp only
  intro f b
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let := S.chain.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let := S.chain.finiteDimensional
  let C := S.chain.subfieldChain E hS.1.1.snd
  let e₀ := S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0
  let φ := (C.layerReduction b).comp e₀.symm.toMonoidHom
  have he (u : U[S]) : relativeEndUnits E (e₀.symm u).val = u.val :=
    congrArg Subtype.val (e₀.apply_symm_apply u)
  have hφ : IsLayerReduction C U[S] (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
      hu.2 i hv) b φ :=
    C.isLayerReduction_comp _ _ b e₀.symm.toMonoidHom fun u v =>
      congrArg (fun g : G => (g : Module.End F V) v) (he u)
  have hker (u : U[S]) : φ u = 1 ↔ u.val ∈ J₁[S,q] := by
    have hunit : (e₀.symm u).val ∈ C.unitFiltration 1 ↔ u.val ∈ S.chain.unitFiltration 1 := by
      change relativeEndUnits E (e₀.symm u).val ∈ S.chain.unitFiltration 1 ↔ _
      rw [he u]
    change C.layerReduction b (e₀.symm u) = 1 ↔ _
    constructor
    · intro h
      exact SplitTypeJacquet.relativeUnitFiltration_one_le_simpleJOne S q
        ⟨u.property.1, hunit.mp (C.mem_unitFiltration_one_of_layerReduction_eq_one b _ h)⟩
    · intro h
      exact C.layerReduction_eq_one_of_mem b _
        (hunit.mpr (simpleJGroup_le_unitFiltration _ _ _ _ 1 h))
  let hn := SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hS q
  let hle : (J₁[S,q]).subgroupOf U[S] ≤ φ.ker := fun u hu => (hker u).mpr hu
  let extφ := SplitTypeJacquet.extendProductHom hn φ hle
  let eqJ := SplitTypeJacquet.simpleJ_eq_sup S hr hS q
  let eJ := MulEquiv.subgroupCongr eqJ
  let red := extφ.comp eJ.toMonoidHom
  have hredU : red.comp ι[S,q] = φ := by
    apply MonoidHom.ext
    intro u
    change extφ (Subgroup.inclusion le_sup_left u) = φ u
    exact SplitTypeJacquet.extendProductHom_apply_left hn φ hle u
  refine ⟨red, (SplitTypeJacquet.extendProductHom_surjective hn φ hle
    ((C.layerReduction_surjective b).comp e₀.symm.surjective)).comp eJ.surjective, ?_, ?_⟩
  · rw [hredU]
    exact hφ
  · intro j
    change eJ j ∈ extφ.ker ↔ _
    rw [SplitTypeJacquet.extendProductHom_ker hn φ hle (fun u hu => (hker u).mp hu)]
    rfl

/-- A tuple of layer matrices has a relative integral lift whose determinant reduces
to the product of the layer determinants. -/
private theorem exists_layerDeterminantLift (L : LatticeChain 𝒪[F] F V)
    {E : Type uE} [Field E] [Algebra F E] [Module E V] [IsScalarTower F E V]
    [FiniteDimensional F E] [IsDiscreteValuationRing (subfieldIntegers F E)]
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    let C := L.subfieldChain E hE
    let k := ResidueField (subfieldIntegers F E)
    ∀ {f : ℕ} {b : ∀ i : Fin C.period, Module.Basis (Fin f) k (C.Layer (i : ℕ))}
      {φ : C.unitFiltration 0 →* (Fin C.period → GeneralLinear f k)},
      IsLayerReduction C (C.unitFiltration 0)
        (fun _ hu i _ hv => C.apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ →
      ∀ z : Fin C.period → GeneralLinear f k, ∃ (u : C.unitFiltration 0)
        (a : (subfieldIntegers F E)ˣ),
        φ u = z ∧ ((a : subfieldIntegers F E) : E) = LinearMap.det (u.val : Module.End E V) ∧
        Units.map (residue (subfieldIntegers F E)) a = ∏ i, Matrix.GeneralLinearGroup.det (z i) := by
  classical
  dsimp only
  intro f b φ hφ z
  let C := L.subfieldChain E hE
  let O := subfieldIntegers F E
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨w, hw, -, hν, -⟩ := RelativeSplitting.exists_adaptedBasis L hE hπ L hE rfl b
  let c := RelativeSplitting.transition L hE hπ hw rfl hν b
  choose Y hY using fun i : Fin C.period => IntegralMatrices.map_residue_surjective (O := O)
    ((c i)⁻¹ * z i * c i)
  let u : C.unitFiltration 0 :=
    ⟨RelativeSplitting.blockUnit w Y, RelativeSplitting.blockUnit_mem_unitFiltration L hE hπ hw hν Y⟩
  let a : Oˣ := ∏ i, Matrix.GeneralLinearGroup.det (Y i)
  refine ⟨u, a, ?_, ?_, ?_⟩
  · funext i
    have hi : φ u i = c i * Matrix.GeneralLinearGroup.map (residue O) (Y i) * (c i)⁻¹ :=
      RelativeSplitting.layerReduction_blockUnit L hE hπ hw rfl hν hφ Y i
    rw [hi, hY]
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  · change ((a : O) : E) = LinearMap.det (RelativeSplitting.blockUnit w Y : Module.End E V)
    rw [RelativeSplitting.blockUnit_val, RelativeSplitting.blockEnd_apply, LinearMap.det_toLin,
      Matrix.det_blockDiagonal]
    change algebraMap O E ((↑(∏ i, Matrix.GeneralLinearGroup.det (Y i))) : O) = _
    simp only [Units.coe_prod, map_prod, Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
    rfl
  · simp only [a, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Matrix.GeneralLinearGroup.map_det, hY]
    simp [mul_comm, mul_left_comm]

private theorem hom_eq_of_layerReduction_eq {A B D : Type*} [Group A] [Group B] [Group D]
    (red : A →* B) (ξ : A →* D) (h : ∀ a, red a = 1 → ξ a = 1) {x y : A}
    (hxy : red x = red y) : ξ x = ξ y := by
  have hker : red (y⁻¹ * x) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
  calc
    ξ x = ξ (y * (y⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = ξ y := by rw [map_mul, h _ hker, mul_one]

set_option maxHeartbeats 8000000 in
/-- The residue determinant character of a β-extension difference is the product of
the layer determinant characters on `J/J¹`. -/
theorem betaExtensionCharacter_eq_layerDeterminants
    (S : Stratum 𝒪[F] F V) (hS : S.IsSimple) (q : S.DefiningSequenceChoice)
    (ξ : J[S,q] →* ℂˣ) (hξ : ∀ j : J[S,q], j.val ∈ J₁[S,q] → ξ j = 1)
    (hdet : BetaExtensionDeterminantCondition S hS q ξ) :
    let E := elementAlgebra S.b
    letI := hS.1.1.fst.toField
    letI := S.chain.finiteDimensional_subfield E
    letI := subfieldIntegers_isDiscreteValuationRing F E
    let C := S.chain.subfieldChain E hS.1.1.snd
    let k := ResidueField (subfieldIntegers F E)
    ∀ {f : ℕ} {b : ∀ i : Fin C.period, Module.Basis (Fin f) k (C.Layer (i : ℕ))}
      {red : J[S,q] →* (Fin C.period → GeneralLinear f k)},
      IsLayerReduction C U[S] (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b (red.comp ι[S,q]) →
      (∀ j : J[S,q], red j = 1 ↔ j.val ∈ J₁[S,q]) →
      ∃ χ : kˣ →* ℂˣ, ∀ j : J[S,q],
        ξ j = ∏ i : Fin C.period, χ (Matrix.GeneralLinearGroup.det (red j i)) := by
  classical
  dsimp only
  intro f b red hred hker
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let := S.chain.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let C := S.chain.subfieldChain E hS.1.1.snd
  let O := subfieldIntegers F E
  let : FiniteDimensional F V := S.chain.finiteDimensional
  let e₀ := S.chain.relativeUnitFiltrationEquiv hS.1.1.snd (adjoin_elementGenerator S.b) 0
  let φ := (red.comp ι[S,q]).comp e₀.toMonoidHom
  have hφ : IsLayerReduction C (C.unitFiltration 0)
      (fun _ hu i _ hv => C.apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ := by
    intro u i v hv
    exact hred (e₀ u) i v hv
  obtain ⟨χ, hχ⟩ := hdet
  refine ⟨χ, fun j => ?_⟩
  obtain ⟨u, a, hu, ha, hres⟩ := exists_layerDeterminantLift (E := E) S.chain hS.1.1.snd hφ (red j)
  let xJ := ι[S,q] (e₀ u)
  have hredx : red xJ = red j := hu
  have hξeq : ξ j = ξ xJ :=
    hom_eq_of_layerReduction_eq red ξ (fun x hx => hξ x ((hker x).mp hx)) hredx.symm
  have hχx : ξ xJ = χ (Units.map (residue O) a) := hχ u.val (e₀ u).2 a ha
  exact hξeq.trans (hχx.trans ((congrArg χ hres).trans (map_prod χ _ _)))

section BasisChange

variable {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]
  [Module K V] [Module O V] [IsScalarTower O K V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two choices of layer bases give reduction maps conjugate in each factor. -/
theorem IsLayerReduction.exists_conjugator (L : LatticeChain O K V)
    {U : Subgroup G}
    {hU : ∀ u ∈ U, ∀ (i : ℤ) (v : V), v ∈ L.lattice i → (u : Module.End F V) v ∈ L.lattice i}
    {e f : ℕ} {b b' : ∀ i : Fin e, Module.Basis (Fin f) (ResidueField O) (L.Layer (i : ℕ))}
    {φ φ' : U →* (Fin e → GeneralLinear f (ResidueField O))}
    (hφ : IsLayerReduction L U hU b φ) (hφ' : IsLayerReduction L U hU b' φ') :
    ∃ c : Fin e → GeneralLinear f (ResidueField O), ∀ u : U, ∀ i,
      φ' u i = c i * φ u i * (c i)⁻¹ := by
  classical
  let k := ResidueField O
  let toLin := Matrix.GeneralLinearGroup.toLin (n := Fin f) (R := k)
  let c := fun i => toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv ((b i).equivFun.symm.trans (b' i).equivFun))
  have hc (i : Fin e) (z : L.Layer (i : ℕ)) :
      (toLin (c i) : Module.End k (Fin f → k)) ((b i).equivFun z) = (b' i).equivFun z := by
    rw [show toLin (c i) = _ from toLin.apply_symm_apply _]
    change (b' i).equivFun ((b i).equivFun.symm ((b i).equivFun z)) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨c, fun u i => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply toLin.injective
  rw [map_mul, map_mul]
  apply Units.ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (b i).equivFun.surjective x
  obtain ⟨v, hv, rfl⟩ := L.intervalMk_surjective _ _ z
  have h₁ : (toLin (φ u i) : Module.End k (Fin f → k))
      ((b i).equivFun (L.intervalMk _ _ v hv)) =
        (b i).equivFun (L.intervalMk _ _ ((u.val : Module.End F V) v) (hU u u.2 _ v hv)) :=
    (hφ u i v hv).symm
  have h₂ : (toLin (φ' u i) : Module.End k (Fin f → k))
      ((b' i).equivFun (L.intervalMk _ _ v hv)) =
        (b' i).equivFun (L.intervalMk _ _ ((u.val : Module.End F V) v) (hU u u.2 _ v hv)) :=
    (hφ' u i v hv).symm
  rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, hc, h₁, hc, h₂]

end BasisChange

end Langlands.BushnellKutzko
