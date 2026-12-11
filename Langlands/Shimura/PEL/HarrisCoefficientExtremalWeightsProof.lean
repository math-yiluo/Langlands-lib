import Langlands.Shimura.PEL.HarrisCoefficientExtremalWeightsStatement
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Rational.HighestWeightRootEndpoint

/-! # Proof of the extremal weights of a Harris coefficient -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Matrix Module
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinearProduct
open scoped Classical TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "δ" => Option (J × Fin n)
local notation "V" => (ℂ ⊗[L] W)
local notation "σ" => D.rationalInvolution
local notation "ℂc" => CommRingCat.of ℂ
local notation "S" => CommAlgCat.of ℂc ℂ
local notation "P" => diagonalRootDatum n J ℂ
local notation "T" => diagonalFactorTorus n J ℂc
local notation "X" => splitTorus.characterLatticeEquiv ℂ δ
local notation "j₋" => (⟨n - 1, by omega⟩ : Fin n)

private def splitDiagonalAction (x : I → Fin n → ℂˣ) : Module.End ℂ V :=
  (ρ.act ℂ ((σ).towerPoints L ℂ ((C.scalarGroupSplitting D.totallyRealBasis ℂ).symm
    ((fun τ => GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) ℂ (fun j => x τ j.down)), 1)))).toLinearMap

private theorem splitDiagonalAction_of_real (g : AlgebraInvolution.Points σ ℝ)
    (x : I → Fin n → ℂˣ) (hg : multiplier σ g = 1)
    (hx : ∀ τ, pointMatrices D C g τ = Matrix.diagonal (fun j => (x τ j : ℂ))) :
    D.coefficientRepresentation ρ g = splitDiagonalAction D C ρ x := by
  let e := C.scalarGroupSplitting D.totallyRealBasis ℂ
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have h : e ((σ).pointsMap j g) =
      ((fun τ => GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) ℂ (fun j => x τ j.down)), 1) := by
    rw [scalarGroupSplitting_pointsMap_real D C]
    apply Prod.ext
    · funext τ
      apply Units.ext
      exact hx τ
    · change Units.map Complex.ofRealHom.toMonoidHom (multiplier σ g) = 1
      rw [hg, _root_.map_one]
  have he := e.eq_symm_apply.mpr h
  change (ρ.act ℂ ((σ).towerPoints L ℂ ((σ).pointsMap j g))).toLinearMap = _
  rw [he]
  rfl

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem splitDiagonalPoint_coordinates (place : I ≃ J) (x : I → Fin n → ℂˣ) :
    let t := (splitTorus.algebraPointsEquiv (R := ℂc) δ ℂ).symm
      (fun q => q.elim 1 fun p => x (place.symm p.1) p.2)
    harrisSplitAffinePointCoordinates (E := E) (n := n) S
      (t ≫ (diagonalFactorInclusion n J ℂc).hom.hom) =
      ((fun i => GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) ℂ
        (fun j => x (place.symm i) j.down)), 1) := by
  let c : δ → ℂˣ := fun q => q.elim 1 fun p => x (place.symm p.1) p.2
  let t := (splitTorus.algebraPointsEquiv (R := ℂc) δ ℂ).symm c
  let Z := (algSpec ℂc).obj (op S)
  let e := Corepresented.affineSectionsAlgEquiv S
  have hu (q : δ) : Units.map e.toAlgHom.toRingHom.toMonoidHom
      (splitTorus.pointsEquiv δ Z t q) = c q := by
    have h := congrFun ((splitTorus.algebraPointsEquiv (R := ℂc) δ ℂ).apply_symm_apply c) q
    apply Units.ext
    rw [show e.toAlgHom.toRingHom = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      from Corepresented.affineSectionsIso_hom_ringHom S]
    exact congrArg Units.val h
  change ((MulEquiv.piCongrRight fun _ : J =>
      Units.mapEquiv (e.toRingEquiv.mapMatrix (m := Fin n)).toMulEquiv).prodCongr
      (Units.mapEquiv e.toRingEquiv.toMulEquiv))
    (GeneralLinearProduct.pointsEquiv n J ℂc Z (t ≫ (diagonalFactorInclusion n J ℂc).hom.hom)) = _
  rw [GeneralLinearProduct.pointsEquiv_diagonalFactorInclusion]
  apply Prod.ext
  · funext i
    change Matrix.GeneralLinearGroup.map e.toAlgHom.toRingHom
      (GeneralLinear.diagonalTorusUnits (Fin n) _ _) = _
    rw [GeneralLinear.map_diagonalTorusUnits]
    exact congrArg (GeneralLinear.diagonalTorusUnits.{0, 0} (Fin n) ℂ)
      (funext fun p => hu (some (i, p.down)))
  · exact hu none

private theorem splitDiagonalAction_of_mem (place : I ≃ J) {m : ℕ} (b : Basis (Fin m) L W)
    (B : (P).Base) (χ : characterLattice T) (y : V) (x : I → Fin n → ℂˣ)
    (hy : (b.baseChange ℂ).equivFun y ∈ (diagonalSplitPinning n J ℂ B).representationWeightSpace
      (harrisSplitCoefficientRepresentation D C ρ b place) χ) :
    splitDiagonalAction D C ρ x y = (∏ τ, ∏ i, (x τ i : ℂ) ^ (X) χ (some (place τ, i))) • y := by
  let r := harrisSplitCoefficientRepresentation D C ρ b place
  let c : δ → ℂˣ := fun q => q.elim 1 fun p => x (place.symm p.1) p.2
  let t := (splitTorus.algebraPointsEquiv (R := ℂc) δ ℂ).symm c
  let j := diagonalFactorInclusion n J ℂc
  let _: IsAffineHom (T).X.hom := (diagonalSplitPinning n J ℂ B).isSplitTorus.isAffineHom
  have hw := (MatrixRepresentation.mem_characterSpace_iff_affine (r.restrict j)
    ((rationalCharacters.equivCharacterLattice T).symm χ) ((b.baseChange ℂ).equivFun y)).mp hy S t
  rw [MatrixRepresentation.affineMatrix_restrict] at hw
  have hchars := splitTorus.characterValue_characterLatticeEquiv_symm ℂ δ ((X) χ) t
  rw [AddEquiv.symm_apply_apply, MulEquiv.apply_symm_apply] at hchars
  change (r.affineMatrix S (t ≫ j.hom.hom) : Matrix (Fin m) (Fin m) ℂ) *ᵥ
      ((b.baseChange ℂ).equivFun y) = (Lie.characterValue χ t : ℂ) • ((b.baseChange ℂ).equivFun y) at hw
  rw [hchars] at hw
  have hmul := harrisSplitCoefficientRepresentation_affineMatrix_mulVec D C ρ b place ℂ
    (t ≫ j.hom.hom) y
  dsimp only at hmul
  rw [splitDiagonalPoint_coordinates (n := n) place x] at hmul
  simp only [Equiv.symm_apply_apply] at hmul
  apply (b.baseChange ℂ).equivFun.injective
  rw [map_smul]
  change _ = _ • (b.baseChange ℂ).equivFun y
  have hmon : (splitTorus.exponentValue δ c (Multiplicative.ofAdd ((X) χ)) : ℂ) =
      ∏ τ, ∏ i, (x τ i : ℂ) ^ (X) χ (some (place τ, i)) := by
    change (↑(∏ q : δ, c q ^ (X) χ q) : ℂ) = _
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Fintype.prod_option,
      Fintype.prod_prod_type, c, Option.elim_none, _root_.one_zpow, one_mul,
      Option.elim_some]
    exact (Fintype.prod_equiv place
      (fun τ => ∏ i, (x τ i : ℂ) ^ (X) χ (some (place τ, i)))
      (fun p => ∏ i, (x (place.symm p) i : ℂ) ^ (X) χ (some (p, i)))
      (fun τ => by rw [Equiv.symm_apply_apply])).symm
  rw [hmon] at hw
  exact hmul.symm.trans hw

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem lastCoord_nonpos_of_mem (B : (P).Base)
    (hB : ∀ a : DiagonalRootIndex n J, a ∈ B.support → a.2.val.2.val = a.2.val.1.val + 1)
    (hn : 0 < n) (i : J) (chi : characterLattice T)
    (hchi : chi ∈ (diagonalSplitPinning n J ℂ B).positiveRootMonoid) :
    (X) chi (some (i, j₋)) ≤ 0 := by
  induction hchi using AddSubmonoid.closure_induction with
  | mem χ hχ =>
    obtain ⟨a, rfl⟩ := hχ
    change (X) ((P).root a.val) (some (i, j₋)) ≤ 0
    rw [diagonalRootDatum_root_coords]
    have hb := hB a.val a.property
    have hne : a.val.2.val.1 ≠ j₋ := by
      intro h
      have hh := congrArg Fin.val h
      have hlt := a.val.2.val.2.isLt
      simp only at hh
      omega
    have hs : some (a.val.1, a.val.2.val.1) ≠ some (i, j₋) :=
      fun h => hne (congrArg Prod.snd (Option.some.inj h))
    simp only [Pi.sub_apply, Pi.single_apply, hs.symm, ite_false, zero_sub, neg_nonpos]
    split <;> norm_num
  | zero => rw [(X).map_zero]; exact le_rfl
  | add x y _ _ hx hy => rw [(X).map_add]; exact add_nonpos hx hy

set_option maxHeartbeats 1300000 in
theorem harrisCoefficientExtremalWeights [FiniteDimensional L W] (hn : 0 < n) :
    HarrisCoefficientExtremalWeightsStatement D C ρ hn := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hirr place
  let b₀ := Module.finBasis L W
  let r := harrisSplitCoefficientRepresentation D C ρ b₀ place
  obtain ⟨B, lam, hB, hlam, hWeyl⟩ := harrisSplitCoefficientWeylTrace D C ρ b₀ place hirr
  let p := diagonalSplitPinning n J ℂ B
  let Sχ := p.representationWeightSpace r
  let q : δ := some (place C.distinguished, j₋)
  let a : I → Fin n → ℤ := fun τ j => (X) (lam + diagonalWeylShift n J ℂ) (some (place τ, j))
  let lowest : ℤ := (X) lam q
  have ha (τ : I) (j : Fin n) : a τ j = (X) lam (some (place τ, j)) + j.rev.val := by
    simp [a, diagonalWeylShift]
  have halast : a C.distinguished j₋ = lowest := by
    rw [ha]
    simp [q, lowest, Fin.val_rev]
    omega
  have hmin (chi : characterLattice T) (hchi : Sχ chi ≠ ⊥) : lowest ≤ (X) chi q := by
    have h := lastCoord_nonpos_of_mem B hB hn (place C.distinguished) _ (hlam.2.2.2 chi hchi)
    rw [(X).map_sub] at h
    exact sub_nonpos.mp h
  have hstrict (j : Fin n) (hj : j ≠ j₋) : a C.distinguished j₋ < a C.distinguished j := by
    let b : DiagonalRootIndex n J := ⟨place C.distinguished, ⟨(j, j₋), hj⟩⟩
    let chi := (P).reflection b lam
    have hchi : Sχ chi ≠ ⊥ := by
      rw [← Submodule.one_le_finrank_iff]
      change 1 ≤ Module.finrank ℂ (p.representationWeightSpace r (p.rootDatum.reflection b lam))
      rw [p.finrank_representationWeightSpace_root_reflection r lam, hlam.2.2.1]
    have hs : lowest ≤ (X) lam (some (place C.distinguished, j)) := by
      have hh := hmin chi hchi
      change lowest ≤ (X) ((P).reflection b lam) q at hh
      rw [diagonalRootDatum_reflection, characterLatticeEquiv_diagonalPermutationAction] at hh
      simpa [q, b, diagonalCoordinatePerm, diagonalRootSwap, Equiv.swap_inv] using hh
    rw [halast, ha]
    have hjlt := j.isLt
    have hjval := Fin.val_ne_iff.mpr hj
    change j.val ≠ n - 1 at hjval
    have hr : 0 < j.rev.val := by rw [Fin.val_rev]; omega
    omega
  let := p.isSplitTorus.isAffineHom
  have hInd : iSupIndep Sχ :=
    (MatrixRepresentation.characterSpace_iSupIndep (r.restrict p.inclusion)).comp
      (rationalCharacters.equivCharacterLattice T).symm.injective
  let hs := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd hlam.2.1
  let bs := fun χ => Module.finBasis ℂ (Sχ χ)
  let bsum := hs.collectedBasis bs
  let := FiniteDimensional.fintypeBasisIndex bsum
  let e := Fintype.equivFin (Σ χ, Fin (Module.finrank ℂ (Sχ χ)))
  let b := (bsum.reindex e).map (b₀.baseChange ℂ).equivFun.symm
  let wt i := (e.symm i).1
  have hw i : (b₀.baseChange ℂ).equivFun (b i) ∈ Sχ (wt i) := by
    simp only [b, Basis.map_apply, Basis.reindex_apply, LinearEquiv.apply_symm_apply]
    exact hs.collectedBasis_mem bs (e.symm i)
  have hwt i : Sχ (wt i) ≠ ⊥ := by
    intro h
    have hz : (b₀.baseChange ℂ).equivFun (b i) = 0 := by simpa [h] using hw i
    exact b.ne_zero i ((b₀.baseChange ℂ).equivFun.map_eq_zero_iff.mp hz)
  let wts i τ j := (X) (wt i) (some (place τ, j))
  have hgroup (x : I → Fin n → ℂˣ) i : splitDiagonalAction D C ρ x (b i) =
      (∏ τ, ∏ j, (x τ j : ℂ) ^ wts i τ j) • b i :=
    splitDiagonalAction_of_mem D C ρ place b₀ B (wt i) (b i) x (hw i)
  refine ⟨_, b, wts, a, ?_, ?_, hstrict, ?_, ?_, ?_⟩
  · refine ⟨e ⟨lam, ⟨0, ?_⟩⟩, ?_⟩
    · change 0 < Module.finrank ℂ (p.representationWeightSpace r lam)
      rw [hlam.2.2.1]
      omega
    · simp [wts, wt, ← halast, lowest, q]
  · intro i
    rw [halast]
    exact hmin (wt i) (hwt i)
  · intro i
    have h := D.coefficientLie_harrisSplitDiagonalLie_of_mem_weightSpace ρ C place b₀ B
      (wt i) (fun x => if x = q then -1 else 0) (b i) (hw i)
    rw [h]
    congr 1
    rw [Finset.sum_eq_single q]
    · simp [wts, q]
    · intro p _ hp
      simp [hp]
    · simp
  · intro g x hg hx i
    rw [splitDiagonalAction_of_real D C ρ g x hg hx]
    exact hgroup x i
  · intro x
    constructor
    · change LinearMap.trace ℂ V (splitDiagonalAction D C ρ x) = _
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hgroup]
      simp
    · simpa only [Units.val_one, _root_.one_zpow, one_mul] using hWeyl x 1

end Langlands.Shimura.KottwitzReal
