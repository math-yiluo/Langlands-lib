import Langlands.Representation.RealReductive.Bridge.HarrisDistinguishedDiscreteSeriesLowestKTypeStatement
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixAtomHighestWeight
import Langlands.Representation.RealReductive.Bridge.HarrisPacketLowestKTypeMatrixReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixComplementType

/-! # Reduction of the matrix lowest compact type to the distinguished place -/

noncomputable section

open Module MeasureTheory Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.FiniteVectors
open scoped BigOperators Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1500000

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable {n : ℕ} {I : Type u} [DecidableEq I] (d : I)

local notation "Ic" => {i : I // i ≠ d}
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "L₁" => HarrisUnitaryLieAlgebra n Unit
local notation "E" => harrisRootVector (n := n) (I := I)
local notation "E₁" => harrisRootVector (n := n) (I := Unit) ()
local notation "inc" => harrisFactorLieInclusion n d
local notation "pr" => harrisFactorLieProjection n d
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem factor_inclusion_root (p q : Fin n) : inc (E₁ p q) = E d p q := by
  apply HarrisUnitaryLieAlgebra.ext
  rw [harrisFactorLieInclusion_matrices]
  change (Pi.single d ((Pi.single () (Matrix.single p q (1 : ℂ)) : Unit → Mat) ()) : I → Mat) = _
  rw [Pi.single_eq_same]
  rfl

private theorem factor_projection_root (p q : Fin n) : pr (E d p q) = E₁ p q := by
  rw [← factor_inclusion_root d, harrisFactorLieProjection_inclusion]

private theorem factor_projection_root_of_ne (i : Ic) (p q : Fin n) : pr (E i.val p q) = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  rw [harrisFactorLieProjection_matrices]
  change (Pi.single i.val (Matrix.single p q (1 : ℂ)) : I → Mat) d = 0
  rw [Pi.single_eq_of_ne i.property.symm]

private theorem factor_root_compact_iff (p q : Fin n) :
    E d p q ∈ harrisUnitaryCompactLie n I d ↔ E₁ p q ∈ harrisUnitaryCompactLie n Unit () := by
  simp [harrisRootVector_mem_compactLie_iff]

variable [Fintype I]

private theorem coefficient_highestWeight_at_factor
    {V : Type a} [AddCommGroup V] [Module ℂ V] (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    {c : I → Fin n → ℤ} {c₀ : Fin n → ℤ} (hd : c d = c₀)
    {ν : I → Fin n → ℂ} {v : V}
    (hv : IsProductHighestWeightVectorFor ξ (fun i p => (c i p : ℝ)) ν v) :
    IsProductHighestWeightVectorFor (ξ.comp inc) (fun _ p => (c₀ p : ℝ)) (fun _ => ν d) v := by
  refine ⟨hv.1, ?_, ?_⟩
  · intro Y hY
    change ξ (inc (HarrisUnitaryLieAlgebra.mk Y)) v = 0
    apply hv.2.1
    intro i p q hpq
    change (inc (HarrisUnitaryLieAlgebra.mk Y)).matrices i p q = 0
    rw [harrisFactorLieInclusion_matrices]
    by_cases hi : i = d
    · subst i
      rw [Pi.single_eq_same]
      exact hY () p q (by simpa only [hd] using hpq)
    · rw [Pi.single_eq_of_ne hi]
      rfl
  · intro Y hY
    let Z := inc (HarrisUnitaryLieAlgebra.mk Y)
    change ξ Z v = (∑ i : Unit, ∑ p, ν d p * Y i p p) • v
    have h := hv.2.2 Z fun i p q hpq => by
      change Z.matrices i p q = 0
      dsimp only [Z]
      rw [harrisFactorLieInclusion_matrices]
      by_cases hi : i = d
      · subst i
        rw [Pi.single_eq_same]
        exact hY () p q hpq
      · rw [Pi.single_eq_of_ne hi]
        rfl
    change ξ Z v = (∑ i, ∑ p, ν i p * Z.matrices i p p) • v at h
    rw [h]
    congr 1
    calc
      (∑ i, ∑ p, ν i p * Z.matrices i p p) = ∑ p, ν d p * Y () p p := by
        rw [Finset.sum_eq_single d]
        · simp [Z]
        · intro i _ hi
          simp [Z, Pi.single_eq_of_ne hi]
        · simp
      _ = ∑ i : Unit, ∑ p, ν d p * Y i p p :=
        (Fintype.sum_unique (fun i : Unit => ∑ p, ν d p * Y i p p)).symm

section Coordinates

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d)
  (X : Subrepresentation (normCompactRepresentation (harrisMatrixCompactComplement n d) R.action))
  [FiniteDimensional ℂ X.toSubmodule]
  (hX : X.toSubmodule ≤
    (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule)
  (T : HarrisMatrixRealRepresentation.{0,h} n Unit ())

local notation "Rfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule
local notation "Tfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () T.action)).toSubmodule
local notation "m" => Module.finrank ℂ X.toSubmodule
local notation "δ" => harrisMatrixAtomDifferential n d R X hX

private theorem atom_differential_distinguished (p q : Fin n) : δ (E d p q) = 0 := by
  have hr : harrisMatrixComplementLieRestriction n d (E d p q) = 0 := by
    funext i
    rw [harrisMatrixComplementLieRestriction_apply]
    change Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))
      ((Pi.single d (Matrix.single p q (1 : ℂ)) : I → Mat) i.val) = 0
    rw [Pi.single_eq_of_ne i.property, map_zero]
  ext i j
  simp [harrisMatrixAtomDifferential_apply, hr]

set_option backward.isDefEq.respectTransparency false in
private theorem product_highestWeight_iff
    (f : Rfin ≃ₗ[ℂ] (Fin m → Tfin))
    (hf : ∀ (Y : L) (x : Rfin) (j : Fin m),
      f.toFun ((R.lie Y).toFun x) j =
        (T.lie (pr Y)).toFun (f.toFun x j) + ∑ l, δ Y j l • f.toFun x l)
    {c : I → Fin n → ℤ} {c₀ : Fin n → ℤ} (hd : c d = c₀)
    (hc : ∀ i : Ic, c i.val = fun p => (p.val : ℤ)) (wt : I → Fin n → ℂ) (x : Rfin) :
    x ∈ harrisMatrixCompactHighestWeightSpace R.lie d c wt ↔
      (∀ j, f x j ∈ harrisDistinguishedCompactHighestWeightSpace T c₀ (wt d)) ∧
      ∀ ℓ : Module.Dual ℂ Tfin,
        IsHarrisMatrixAtomHighestWeight d δ (fun i => wt i.val) (fun j => ℓ (f x j)) := by
  have atD (p q : Fin n) (j : Fin m) : f (R.lie (E d p q) x) j = T.lie (E₁ p q) (f x j) := by
    have h := hf (E d p q) x j
    change f (R.lie (E d p q) x) j =
      T.lie (pr (E d p q)) (f x j) + ∑ l, δ (E d p q) j l • f x l at h
    rw [h, factor_projection_root, atom_differential_distinguished d R X hX]
    simp
  have atC (i : Ic) (p q : Fin n) (j : Fin m) (ℓ : Module.Dual ℂ Tfin) :
      (δ (E i.val p q) *ᵥ (fun l => ℓ (f x l))) j = ℓ (f (R.lie (E i.val p q) x) j) := by
    have h := hf (E i.val p q) x j
    change f (R.lie (E i.val p q) x) j =
      T.lie (pr (E i.val p q)) (f x j) + ∑ l, δ (E i.val p q) j l • f x l at h
    rw [h, factor_projection_root_of_ne]
    simp [Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul]
  have hcmp (i : Ic) (p q : Fin n) : c i.val q < c i.val p ↔ q < p := by
    rw [hc i]
    change (q.val : ℤ) < (p.val : ℤ) ↔ q.val < p.val
    norm_cast
  have sep {a b : Tfin} (h : ∀ ℓ : Module.Dual ℂ Tfin, ℓ a = ℓ b) : a = b :=
    sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => by rw [map_sub, h, sub_self])
  constructor
  · intro hx
    refine ⟨fun j => ⟨?_, ?_⟩, fun ℓ => ⟨?_, ?_⟩⟩
    · intro p q hpq hk
      rw [← atD, hx.1 d p q (by simpa only [hd] using hpq) ((factor_root_compact_iff d p q).mpr hk),
        f.map_zero]
      rfl
    · intro p
      rw [← atD, hx.2, f.map_smul]
      rfl
    · intro i p q hpq
      funext j
      rw [atC, hx.1 i.val p q ((hcmp i p q).mpr hpq)
        ((harrisRootVector_mem_compactLie_iff d i.val p q).mpr (Or.inl i.property)), f.map_zero]
      exact ℓ.map_zero
    · intro i p
      funext j
      rw [atC, hx.2, f.map_smul]
      exact ℓ.map_smul _ _
  · rintro ⟨hD, hC⟩
    constructor
    · intro i p q hpq hk
      apply f.injective
      rw [f.map_zero]
      funext j
      change f (R.lie (E i p q) x) j = 0
      by_cases hi : i = d
      · subst i
        rw [atD]
        exact (hD j).1 p q (by simpa only [hd] using hpq) ((factor_root_compact_iff d p q).mp hk)
      · apply sep
        intro ℓ
        rw [← atC ⟨i, hi⟩, ℓ.map_zero]
        exact congrFun ((hC ℓ).1 ⟨i, hi⟩ p q ((hcmp ⟨i, hi⟩ p q).mp hpq)) j
    · intro i p
      apply f.injective
      rw [f.map_smul]
      funext j
      change f (R.lie (E i p p) x) j = wt i p • f x j
      by_cases hi : i = d
      · subst i
        rw [atD]
        exact (hD j).2 p
      · apply sep
        intro ℓ
        rw [← atC ⟨i, hi⟩, map_smul]
        exact congrFun ((hC ℓ).2 ⟨i, hi⟩ p) j

private theorem product_highestWeight_finrank_one
    (f : Rfin ≃ₗ[ℂ] (Fin m → Tfin))
    (W : Submodule ℂ Rfin) (W₁ : Submodule ℂ Tfin) (wt : Ic → Fin n → ℂ)
    (hmem : ∀ x, x ∈ W ↔ (∀ j, f x j ∈ W₁) ∧
      ∀ ℓ : Module.Dual ℂ Tfin,
        IsHarrisMatrixAtomHighestWeight d δ wt (fun j => ℓ (f x j)))
    (hline : finrank ℂ W₁ = 1) {z : Fin m → ℂ} (hz : z ≠ 0)
    (hzw : IsHarrisMatrixAtomHighestWeight d δ wt z)
    (hzline : ∀ y, IsHarrisMatrixAtomHighestWeight d δ wt y → ∃ t : ℂ, t • z = y) :
    finrank ℂ W = 1 := by
  have hW₁ : W₁ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hline
    nomatch hline
  obtain ⟨v₀, hv₀, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁
  let y := f.symm (fun j => z j • v₀)
  have hycoord (j : Fin m) : f y j = z j • v₀ :=
    congrFun (f.apply_symm_apply (fun j => z j • v₀)) j
  have hyne : y ≠ 0 := by
    intro hy
    apply hz
    funext j
    have hzero : z j • v₀ = 0 := by rw [← hycoord, hy, f.map_zero]; rfl
    exact (smul_eq_zero.mp hzero).resolve_right hv₀ne
  have hy : y ∈ W := by
    apply (hmem y).mpr
    refine ⟨?_, fun ℓ => ?_⟩
    · intro j
      rw [hycoord]
      exact W₁.smul_mem _ hv₀
    · have hℓ : (fun j => ℓ (f y j)) = ℓ v₀ • z := by
        funext j
        rw [hycoord, map_smul]
        exact mul_comm _ _
      rw [hℓ]
      constructor
      · intro i p q hpq
        rw [Matrix.mulVec_smul, hzw.1 i p q hpq, smul_zero]
      · intro i p
        rw [Matrix.mulVec_smul, hzw.2, smul_comm (ℓ v₀)]
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_eq_one ℂ hv₀ne
  have hspan : W = Submodule.span ℂ {y} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem y W).mpr hy)
    intro x hx
    have hcoords := (hmem x).mp hx
    have expand (j : Fin m) : ℓ (f x j) • v₀ = f x j := by
      obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hline
        (show (⟨v₀, hv₀⟩ : W₁) ≠ 0 from fun e => hv₀ne (congrArg Subtype.val e)) ⟨_, hcoords.1 j⟩
      have h := congrArg Subtype.val ht
      change t • v₀ = f x j at h
      rw [← h, map_smul, hℓ, smul_eq_mul, mul_one]
    obtain ⟨t, ht⟩ := hzline _ (hcoords.2 ℓ)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨t, f.injective ?_⟩
    rw [f.map_smul]
    funext j
    change t • f y j = f x j
    rw [hycoord, smul_smul, show t * z j = ℓ (f x j) from congrFun ht j, expand]
  rw [hspan, finrank_span_singleton hyne]

end Coordinates

/-- The one-place lowest compact type theorem implies the corresponding matrix
theorem with any finite set of compact-complement places. -/
def HarrisMatrixLowestKTypeFromDistinguishedStatement : Prop :=
  HarrisDistinguishedDiscreteSeriesLowestKTypeStatement.{a,h} n →
    HarrisMatrixDiscreteSeriesLowestKTypeStatement.{u,a,h} n d

theorem harrisMatrixDiscreteSeriesLowestKType_of_distinguished :
    HarrisMatrixLowestKTypeFromDistinguishedStatement.{u,a,h} (n := n) d := by
  classical
  intro hOne R μ hμ hDS V _ _ _ _ ξ hchar
  obtain ⟨X, hA, hfinite, hX⟩ := exists_harrisMatrixComplementAtom n d R
  let _ : FiniteDimensional ℂ X.toSubmodule := hfinite
  let τ := harrisMatrixAtomType n d R X
  let T := harrisMatrixAtomMultiplicity n d R X hA hDS.1
  let _ : LocallyCompactSpace (HarrisUnitaryGroup n Unit ()) :=
    locallyCompactSpace_harrisUnitaryGroup (n := n) (d := ())
  let _ : CompactSpace (harrisMatrixCompactComplement n d) :=
    compactSpace_harrisMatrixCompactComplement n d
  let μ₁ : Measure (HarrisUnitaryGroup n Unit ()) := Measure.haar
  let μc : Measure (harrisMatrixCompactComplement n d) := Measure.haar
  have hμ₁ : μ₁.IsHaarMeasure := inferInstance
  have hμc : μc.IsHaarMeasure := inferInstance
  have hDS₁ : IsHarrisMatrixDiscreteSeries n Unit () T.action μ₁ :=
    (harrisMatrixMultiplicityRepresentation_statement n d R τ
      (continuous_harrisMatrixAtomType n d R X) hDS.1
      (harrisMatrixAtomType_unitary n d R X hDS.1)
      (harrisMatrixAtomType_irreducible n d R X hA)
      (harrisMatrixAtomType_nontrivial n d R X hA) μ μ₁ μc hμ hμ₁ hμc).mp hDS
  have hchar₁ : HasCommonInfinitesimalCharacter (ξ.comp inc) T.lie :=
    hasCommonInfinitesimalCharacter_harrisMatrixMultiplicity n d R τ hchar
  obtain ⟨c₀, hc₀, hOne⟩ := hOne T μ₁ hμ₁ hDS₁ (ξ.comp inc) hchar₁
  let c (i : I) (p : Fin n) : ℤ := if i = d then c₀ p else (p.val : ℤ)
  have hd : c d = c₀ := by funext p; simp [c]
  have hc (i : Ic) : c i.val = fun p => (p.val : ℤ) := by
    funext p
    simp [c, i.property]
  have hInjective (i : I) : Function.Injective (c i) := by
    by_cases hi : i = d
    · subst i
      rw [hd]
      exact hc₀
    · rw [hc ⟨i, hi⟩]
      exact fun _ _ h => Fin.ext (Int.ofNat.inj h)
  have hStrict (i : Ic) : StrictMono (fun p => (c i.val p : ℝ)) := by
    rw [hc i]
    intro p q hpq
    change ((p.val : ℤ) : ℝ) < ((q.val : ℤ) : ℝ)
    exact_mod_cast (show p.val < q.val from hpq)
  obtain ⟨f, hf⟩ := exists_harrisMatrixAtomFiniteIntertwiner n d R X hX hA hDS.1
  have hmem := product_highestWeight_iff d R X hX T f hf hd hc
  obtain ⟨wtc, z, hz, hzc, hzline⟩ := exists_harrisMatrixAtomHighestWeight_line d R X hX hA
  refine ⟨c, hInjective, fun v ν hv => ?_⟩
  obtain ⟨hline₁, hweights₁⟩ := hOne v (ν d) (coefficient_highestWeight_at_factor d ξ hd hv)
  have hatom (i : Ic) : wtc i = ν i.val :=
    harrisMatrixAtomHighestWeight_eq_coefficient d R X hX ξ hchar hStrict hv hz hzc i
  let low (i : I) (p : Fin n) : ℂ := ν i p + harrisPositiveNoncompactRootSum d c i p
  let low₁ (p : Fin n) : ℂ := ν d p + harrisPositiveNoncompactRootSum () (fun _ => c₀) () p
  have hlowD : low d = low₁ := by
    funext p
    simp [low, low₁, harrisPositiveNoncompactRootSum_distinguished, hd]
  have hlowC : (fun i : Ic => low i.val) = wtc := by
    funext i p
    simp [low, harrisPositiveNoncompactRootSum_of_ne d c i.property, hatom i]
  refine ⟨product_highestWeight_finrank_one d R X hX T f
    (harrisMatrixCompactHighestWeightSpace R.lie d c low)
    (harrisDistinguishedCompactHighestWeightSpace T c₀ low₁) wtc
    (fun x => by simpa only [hlowD, hlowC] using hmem low x) hline₁ hz hzc hzline, ?_⟩
  intro wt x hx hwt
  obtain ⟨j, hj⟩ : ∃ j, f x j ≠ 0 := by
    by_contra! h
    apply hx
    apply f.injective
    rw [f.map_zero]
    exact funext h
  have hxw := (hmem wt x).mp hwt
  obtain ⟨N₀, hN₀, hbound⟩ := hweights₁ (wt d) (f x j) hj (hxw.1 j)
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_ne_zero ℂ hj
  have hlne : (fun l => ℓ (f x l)) ≠ 0 := fun h => hℓ (congrFun h j)
  have hcompact (i : Ic) : wt i.val = ν i.val :=
    harrisMatrixAtomHighestWeight_eq_coefficient d R X hX ξ hchar hStrict hv hlne (hxw.2 ℓ) i
  refine ⟨fun i => if i = d then N₀ else fun _ _ => 0, ?_, ?_⟩
  · intro i p q hpq
    by_cases hi : i = d
    · subst i
      simpa only [ite_true] using hN₀ p q (by simpa only [hd] using hpq)
    · simp [hi]
  · intro i p
    by_cases hi : i = d
    · subst i
      simpa only [harrisPositiveNoncompactRootSum_distinguished, hd, ite_true] using hbound p
    · simp [hi, hcompact ⟨i, hi⟩, harrisPositiveNoncompactRootSum_of_ne d c hi]

end Langlands.RealReductive.Bridge
