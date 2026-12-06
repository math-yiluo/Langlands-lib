import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.BaseChange.SubfieldPrincipalUnitChain
import Langlands.BaseChange.SubfieldStandardChain
import Langlands.BushnellKutzko.FundamentalStratumPowerCondition
import Langlands.BushnellKutzko.StratumSemilinearTransport
import Langlands.Representation.Geometric.WeylUniquenessProof
import Mathlib.Algebra.Module.TransferInstance

/-! # Principal units in coordinates of normalized parahorics -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

open SubfieldCommutantGroup

universe u v w

section Composition

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π) {m : ℕ}

/-- Each element of the first unit filtration of a composition chain has an integral
lift with upper unitriangular reduction. -/
theorem exists_integralLift_of_mem_unitFiltration_one (B : BlockShape (m + 1))
    (g : GL (Fin (m + 1)) F)
    (hg : Matrix.GeneralLinearGroup.toLin g ∈ (compositionChain hπ B).unitFiltration 1) :
    ∃ k : GL (Fin (m + 1)) 𝒪[F], Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k = g ∧
      (∀ i j : Fin (m + 1), j < i → k.val i j ∈ 𝓂[F]) ∧
      ∀ i : Fin (m + 1), k.val i i - 1 ∈ 𝓂[F] := by
  have hg0 := (compositionChain hπ B).unitFiltration_antitone
    (show (0 : ℕ) ≤ 1 by decide) hg
  obtain ⟨hint, -⟩ := (toLin_mem_unitFiltration_zero_compositionChain_iff_red hπ B g).mp hg0
  obtain ⟨k, rfl⟩ : ∃ k : GL (Fin (m + 1)) 𝒪[F],
      Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k = g := hint
  let L := compositionChain hπ B
  let b := Pi.basisFun F (Fin (m + 1))
  have hν (i : Fin (m + 1)) : 0 ≤ L.index hπ (b i) ∧ L.index hπ (b i) < L.period := by
    change 0 ≤ (compositionChain hπ B).index hπ (Pi.basisFun F _ i) ∧
      (compositionChain hπ B).index hπ (Pi.basisFun F _ i) < (compositionChain hπ B).period
    rw [index_basisFun_compositionChain, period_compositionChain]
    exact ⟨by positivity, by exact_mod_cast (compositionJump B i).isLt⟩
  have hentries := (L.mem_endFiltration_iff_integral_entries hπ b
    (compositionChain_splits hπ B) hν (show (0 : ℤ) ≤ 1 by decide) le_rfl _).mp hg.2.2
  have hmatrix :
      LinearMap.toMatrix b b
        ((Matrix.GeneralLinearGroup.toLin
          (Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k) : Module.End F _) - 1) =
        (RingHom.mapMatrix (𝒪[F]).subtype) (k.val - 1) := by
    rw [map_sub, map_sub, LinearMap.toMatrix_one, map_one]
    rw [show b = Pi.basisFun F _ from rfl, LinearMap.toMatrix_eq_toMatrix',
      Matrix.GeneralLinearGroup.coe_toLin, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rfl
  rw [hmatrix] at hentries
  have hsmall (i j : Fin (m + 1)) (hji : j ≤ i) : (k.val - 1) i j ∈ 𝓂[F] := by
    obtain ⟨a, ha, hma⟩ := hentries i j
    have hle : (blkOf B) j ≤ (blkOf B) i := blockIndex_monotone B hji
    have hjump : ((compositionJump B i : ℕ) : ℤ) ≤ (compositionJump B j : ℕ) := by
      exact le_of_not_gt (fun h => (not_lt_of_ge hle) ((compositionJump_lt_iff B j i).mp h))
    change L.index hπ (b i) < L.index hπ (b j) + 1 → a ∈ 𝓂[F] at hma
    have ha' : a = (k.val - 1) i j := Subtype.ext ha
    rw [ha'] at hma
    apply hma
    change (compositionChain hπ B).index hπ (Pi.basisFun F _ i) <
      (compositionChain hπ B).index hπ (Pi.basisFun F _ j) + 1
    rw [index_basisFun_compositionChain, index_basisFun_compositionChain]
    omega
  exact ⟨k, rfl, fun i j h => by
    simpa [Matrix.sub_apply, Matrix.one_apply_ne h.ne'] using hsmall i j h.le,
    fun i => by simpa [Matrix.sub_apply] using hsmall i i le_rfl⟩

private theorem mem_compositionChain_zero_iff (B : BlockShape (m + 1))
    (x : Fin (m + 1) → F) :
    x ∈ (compositionChain hπ B).lattice 0 ↔ ∀ i, x i ∈ 𝒪[F] := by
  rw [mem_compositionChain]
  constructor
  · intro hx i
    by_cases hi : x i = 0
    · simp [hi]
    rw [mem_integer_iff_ordOf_nonneg hπ hi]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show ordOf hπ (x i) ≤ -1 by omega)
      (show (0 : ℤ) ≤ B.length by positivity)
    have hlt : ((compositionJump B i : ℕ) : ℤ) < B.length := by
      exact_mod_cast (compositionJump B i).isLt
    have hi' := hx i hi
    rw [mul_neg, mul_one] at hmul
    omega
  · intro hx i hi
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (ordOf_nonneg hπ hi (hx i)))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem mem_Kint_of_preserves_integer_coordinates
    (g : GL (Fin (m + 1)) F)
    (hg : ∀ x : Fin (m + 1) → F, (∀ j, x j ∈ 𝒪[F]) ↔
      ∀ j, (Matrix.GeneralLinearGroup.toLin g : Module.End F _) x j ∈ 𝒪[F]) :
    g ∈ Kint F m := by
  have hentry (s : GL (Fin (m + 1)) F)
      (hs : ∀ x : Fin (m + 1) → F, (∀ j, x j ∈ 𝒪[F]) →
        ∀ j, (Matrix.GeneralLinearGroup.toLin s : Module.End F _) x j ∈ 𝒪[F]) :
      ∀ i j, valuation F (s i j) ≤ 1 := by
    intro i j
    apply (Valuation.mem_integer_iff _ _).mp
    have hcoord (k : Fin (m + 1)) : (Pi.single (M := fun _ => F) j 1) k ∈ 𝒪[F] := by
      by_cases h : k = j <;> simp [h]
    simpa [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVec_single_one] using hs _ hcoord i
  refine (mem_Kint_iff g).mpr ⟨hentry g fun x => (hg x).mp, hentry g⁻¹ ?_⟩
  intro x hx
  apply (hg ((Matrix.GeneralLinearGroup.toLin g⁻¹ : Module.End F _) x)).mpr
  simpa only [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, mul_inv_cancel,
    map_one, Units.val_one, Module.End.one_apply] using hx

end Composition

section Transport

variable {F D : Type*} [Field F] [Field D] [Algebra F D]
  {V X : Type*} [AddCommGroup V] [AddCommGroup X] [Module F V] [Module F X]
  [Module D V] [IsScalarTower F D V]

private theorem unitsConj_subfieldUnits (b : V ≃ₗ[F] X) (a : Dˣ) :
    let : Module D X := b.symm.toAddEquiv.module D
    let : IsScalarTower F D X := b.symm.isScalarTower D
    unitsConj b (subfieldUnits F D V a) = subfieldUnits F D X a :=
  Units.ext (LinearMap.ext fun _ => rfl)

end Transport

/-- In a tower `F ⊆ D ⊆ K`, choose coordinates for `K` over `F` in which `Dˣ`
normalizes the standard composition chain of the indicated shape. The zeroth lattice
is the integer ring of `K`. Multiplication by a principal unit of `K` has an integral
matrix in the commutant of `Dˣ`, with upper unitriangular reduction. If the starting
coordinates take integers to integers in both directions, the change of coordinates
has an integral inverse as well as being integral. -/
def SubfieldPrincipalUnitParahoricStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (D : Type v) [Field D] [Algebra F D] [FiniteDimensional F D]
    (K : Type w) [Field K] [Algebra F K] [Algebra D K] [IsScalarTower F D K]
    [FiniteDimensional F K]
    (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ) (b : K ≃ₗ[F] (Fin (m + 1) → F))
    (B : BlockShape (m + 1)),
    B.length = subfieldRamificationIndex F D * Module.finrank D K →
    (∀ i, B.size i = subfieldResidueDegree F D) →
    ∀ (ϖ : subfieldIntegers F K) (_hϖ : Irreducible ϖ) (y : (subfieldIntegers F K)ˣ),
    (y : subfieldIntegers F K) - 1 ∈ subfieldMaximalIdeal F K →
    ∃ (e : K ≃ₗ[F] (Fin (m + 1) → F)) (k : GL (Fin (m + 1)) 𝒪[F]),
      (∀ x, x ∈ subfieldIntegers F K ↔ ∀ j, e x j ∈ 𝒪[F]) ∧
      ((∀ x, x ∈ subfieldIntegers F K ↔ ∀ j, b x j ∈ 𝒪[F]) →
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (b.symm.trans e)) ∈ Kint F m) ∧
      Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k) =
        unitsConj e (subfieldUnits F K K (subfieldIntegerUnits K y)) ∧
      (∀ i j : Fin (m + 1), j < i → k.val i j ∈ 𝓂[F]) ∧
      (∀ i : Fin (m + 1), k.val i i - 1 ∈ 𝓂[F]) ∧
      (let : Module D (Fin (m + 1) → F) := e.symm.toAddEquiv.module D
       let : IsScalarTower F D (Fin (m + 1) → F) := e.symm.isScalarTower D
       (∀ a : Dˣ, subfieldUnits F D (Fin (m + 1) → F) a ∈
          (compositionChain hπ B).stabilizer) ∧
       Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k ∈ subfieldCommutant F D (m + 1))

/-- Proof of `SubfieldPrincipalUnitParahoricStatement`. -/
theorem subfieldPrincipalUnitParahoric : SubfieldPrincipalUnitParahoricStatement.{u, v, w} := by
  intro F _ _ _ _ D _ _ _ K _ _ _ _ _ π hπ m b B hleft hsize ϖ hϖ y hy
  let X := Fin (m + 1) → F
  let L := subfieldBasisChain (F := F) (Module.Basis.singleton (Fin 1) K) hϖ
  have hscalar (a : Dˣ) :
      subfieldUnits F D K a = subfieldUnits F K K (Units.map (algebraMap D K) a) := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    change (a : D) • x = algebraMap D K (a : D) * x
    exact Algebra.smul_def _ _
  have hL (a : Dˣ) : subfieldUnits F D K a ∈ L.stabilizer := by
    rw [hscalar]
    exact subfieldBasisChain_normalized (F := F) (Module.Basis.singleton (Fin 1) K) hϖ _
  obtain ⟨M, hM, hzero, -, hp, -, hrefine, -⟩ := subfieldCompleteRefinement F D K L hL
  have hyM : subfieldUnits F K K (subfieldIntegerUnits K y) ∈ M.unitFiltration 1 :=
    hrefine (subfieldPrincipalUnitChain F K ϖ hϖ y hy)
  let : Module D X := b.symm.toAddEquiv.module D
  let : IsScalarTower F D X := b.symm.isScalarTower D
  let bD : K ≃ₗ[D] X :=
    { toAddEquiv := b.toAddEquiv
      map_smul' := fun a x => by
        change b (a • x) = b (a • b.symm (b x))
        rw [b.symm_apply_apply] }
  have hb : M.Corresponds b (M.linearEquivMap b) := by
    intro i x
    rw [M.mem_linearEquivMap, b.symm_apply_apply]
  have hMb (a : Dˣ) : subfieldUnits F D X a ∈ (M.linearEquivMap b).stabilizer := by
    rw [← unitsConj_subfieldUnits b a]
    exact (hb.mem_stabilizer _).mpr (hM a)
  have hper : (M.linearEquivMap b).period =
      subfieldRamificationIndex F D * Module.finrank D X := by
    rw [M.period_linearEquivMap, hp, bD.finrank_eq]
  obtain ⟨g, hg⟩ := SubfieldStandardChain.exists_linearEquiv_compositionChain_of_period
    hπ B (M.linearEquivMap b) hMb hper (hleft.trans (congrArg _ bD.finrank_eq)) hsize
  let e := b.trans g
  have he : M.Corresponds e (compositionChain hπ B) :=
    fun i x => (hb i x).trans (hg i (b x))
  have he₀ (x : K) : x ∈ subfieldIntegers F K ↔ ∀ j, e x j ∈ 𝒪[F] := by
    have h := he 0 x
    rw [hzero, singletonBasisChain_lattice_zero hϖ] at h
    exact h.trans (mem_compositionChain_zero_iff hπ B (e x))
  let gY := Matrix.GeneralLinearGroup.toLin.symm
    (unitsConj e (subfieldUnits F K K (subfieldIntegerUnits K y)))
  have hgY : Matrix.GeneralLinearGroup.toLin gY ∈ (compositionChain hπ B).unitFiltration 1 := by
    simp only [gY, MulEquiv.apply_symm_apply]
    exact (he.mem_unitFiltration _).mpr hyM
  obtain ⟨k, hk, hlow, hdiag⟩ := exists_integralLift_of_mem_unitFiltration_one hπ B gY hgY
  have hkY : Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (𝒪[F]).subtype k) =
      unitsConj e (subfieldUnits F K K (subfieldIntegerUnits K y)) := by
    rw [hk]
    exact Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
  refine ⟨e, k, he₀, ?_, hkY, hlow, hdiag, ?_⟩
  · intro hb₀
    apply mem_Kint_of_preserves_integer_coordinates
    intro x
    rw [MulEquiv.apply_symm_apply]
    change (∀ j, x j ∈ 𝒪[F]) ↔ (∀ j, e (b.symm x) j ∈ 𝒪[F])
    simpa only [b.apply_symm_apply] using (hb₀ (b.symm x)).symm.trans (he₀ (b.symm x))
  · let : Module D X := e.symm.toAddEquiv.module D
    let : IsScalarTower F D X := e.symm.isScalarTower D
    refine ⟨fun a => ?_, ?_⟩
    · rw [← unitsConj_subfieldUnits e a]
      exact (he.mem_stabilizer _).mpr (hM a)
    · rw [mem_subfieldCommutant_iff]
      intro a
      rw [hkY, ← unitsConj_subfieldUnits e a, hscalar]
      apply Commute.map
      exact (Commute.all _ _).map _

end Langlands.BaseChange
