import Langlands.Group.GL.LeviCongruenceSubgroup
import Langlands.Representation.CuspidalSupport.InducedJacquetEvaluation
import Langlands.Representation.Jacquet.CanonicalLiftBijectivityProof
import Langlands.Representation.Jacquet.BlockCompressionProof
import Langlands.Representation.Parabolic.WholeLeviConjugacyProof
import Langlands.Representation.RankinSelberg.HighlyRamified.InducedLevel

/-! # Principal fixed vectors in a representation embedded in normalized induction -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma

open GeneralLinear Conductor RankinSelberg CuspidalSupport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

local notation "T" => F.canonicalTopologicalData
local instance fixedLiftTopologicalSpace : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance fixedLiftValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance fixedLiftIsNonarchimedeanLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance fixedLiftGLTopologicalGroup (n : ℕ) : IsTopologicalGroup (Langlands.GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

/-- In a normalized induction of irreducible admissible blocks, every nonzero
smooth subrepresentation has a principal level vector at a positive level
that works for all the blocks. -/
theorem exists_fixed_of_embedding {k l : ℕ} {r : Fin l → ℕ}
    (total : ∑ i, (r i + 1) = k + 1)
    (A : ∀ i, SmoothRep.{0, 0, 0} ℂ (Langlands.GeneralLinear (r i + 1) F.Carrier))
    (hIrr : ∀ i, (A i).IsIrreducible) (hAdm : ∀ i, (A i).IsAdmissible)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Langlands.GeneralLinear (k + 1) F.Carrier) V)
    (hρ : IsSmooth ρ)
    (j : ρ.IntertwiningMap (F.canonicalNormalizedProductInduced (succBlockShape r total)
      (fun i => (A i).representation))) (hj : j ≠ 0) {b : ℕ} (hb : 0 < b)
    (hA : ∀ i, ∃ v : A i, v ≠ 0 ∧ ∀ g ∈ principalLevelSubgroup F.Carrier (r i) b,
      (A i).representation g v = v) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ principalLevelSubgroup F.Carrier k b, ρ g v = v := by
  classical
  let B := succBlockShape r total
  let σ := B.blockTensor (fun i => (A i).representation)
  let K := principalLevelOpenSubgroup F.Carrier k b
  have hK := isCompact_principalLevelOpenSubgroup F.Carrier k b
  let ev := inducedEvaluation T B (σ := σ) j
  have hlevi (m : B.Levi F.Carrier) (v : V) :
      ev (ρ (B.leviEmbedding F.Carrier m) v) =
        ((T).leviHalfModulus B m : ℂ) • σ m (ev v) :=
    inducedEvaluation_levi T B (σ := σ) j m v
  have hunip (u : B.unipotentRadical F.Carrier) (v : V) :
      ev (ρ (u : B.parabolic F.Carrier) v) = ev v :=
    inducedEvaluation_unipotent T B (σ := σ) j u v
  let q := jacquetEvaluation T B (σ := σ) j
  have hq : q ≠ 0 := jacquetEvaluation_ne_zero T B j hj
  let : σ.IsIrreducible :=
    Parabolic.WholeLeviConjugacyProof.isIrreducible_external_of_admissible A hIrr hAdm
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero q).resolve_right hq
  choose x hx₀ hx using hA
  let w := PiTensorProduct.tprod ℂ x
  have hw₀ : w ≠ 0 := HighlyRamified.tprod_ne_zero_of_ne_zero x hx₀
  obtain ⟨z, hz⟩ := hsurj w
  obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ z
  have hv : ev v = w := hz
  have hvfix (m : B.Levi F.Carrier) (hm : B.leviEmbedding F.Carrier m ∈ K) :
      ev (ρ (B.leviEmbedding F.Carrier m) v) = ev v := by
    let mP := B.leviInParabolic F.Carrier m
    have hmod : (T).leviHalfModulus B m = 1 := by
      have h := HighlyRamified.parabolicHalfModulus_eq_one_of_mem (h := total)
        F K.toSubgroup hK mP hm
      rwa [show mP = (succBlockShape r total).leviInParabolic F.Carrier m from rfl,
        PadicField.TopologicalData.parabolicHalfModulus_section] at h
    have hwfix : σ m w = w := by
      change B.blockTensor (fun i => (A i).representation) m (PiTensorProduct.tprod ℂ x) =
        PiTensorProduct.tprod ℂ x
      rw [BlockShape.blockTensor_tprod]
      congr 1
      funext i
      have h := HighlyRamified.leviProjection_mem_principalLevelSubgroup
        (h := total) (a := b) F mP hm i
      rw [show mP = B.leviInParabolic F.Carrier m from rfl,
        BlockShape.leviProjection_section] at h
      exact hx i _ h
    rw [hlevi, hmod, Units.val_one, one_smul, hv]
    exact hwfix
  obtain ⟨a, ha⟩ := B.deepChamberNonempty T 1 Real.zero_lt_one
  obtain ⟨s, hs⟩ := Jacquet.exists_blockScalar_pow_iwahoriLower_fixed F T B V ρ hρ K hK
    a (BlockShape.IsDeeplyContracting.strict B T ha le_rfl) v
  let d := B.blockScalar F.Carrier a ^ s
  let m₀ := B.blockScalarLevi F.Carrier a ^ s
  have hd : B.leviEmbedding F.Carrier m₀ = d := map_pow (B.leviEmbedding F.Carrier) _ _
  let y := ρ d v
  have hy₀ : ev y ≠ 0 := by
    change ev (ρ d v) ≠ 0
    rw [← hd, hlevi, hv]
    refine smul_ne_zero ((T).leviHalfModulus B m₀).ne_zero ?_
    intro h
    have h' := congrArg (σ m₀⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, map_zero] at h'
    exact hw₀ h'
  have horbit (g : K) : ev (ρ g.val y) = ev y := by
    obtain ⟨l₁, hl₁, m₁, hm₁, u₁, hu₁, hprod⟩ :=
      B.exists_principalLevel_factor F.Carrier b hb (inv_mem g.property)
    have hrev : g.val = u₁⁻¹ * m₁⁻¹ * l₁⁻¹ := by
      simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv hprod
    have hl := hs l₁⁻¹ (inv_mem hl₁)
    obtain ⟨u, hu, he⟩ := (inv_mem hu₁.2 : u₁⁻¹ ∈ B.unipotentSubgroup F.Carrier)
    obtain ⟨m, hm⟩ := (inv_mem hm₁.2 : m₁⁻¹ ∈ B.leviSubgroup F.Carrier)
    have hmK : B.leviEmbedding F.Carrier m ∈ K := hm.symm ▸ inv_mem hm₁.1
    have hcomm : Commute (B.blockScalar F.Carrier a) (B.leviEmbedding F.Carrier m) :=
      Jacquet.blockScalar_mul_eq_of_mem_leviSubgroup F B a ⟨m, rfl⟩
    have hcommPow : Commute d (B.leviEmbedding F.Carrier m) := hcomm.pow_left s
    rw [hrev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      show ρ l₁⁻¹ y = y from hl, ← he, ← hm]
    change ev
      (ρ ((⟨u, hu⟩ : B.unipotentRadical F.Carrier) : B.parabolic F.Carrier)
        (ρ (B.leviEmbedding F.Carrier m) (ρ d v))) = _
    rw [hunip, ← Module.End.mul_apply, ← map_mul, ← hcommPow.eq,
      map_mul, Module.End.mul_apply, ← hd, hlevi, hvfix m hmK]
    change _ = ev (ρ d v)
    rw [← hd, hlevi]
  let v' := Compact.averageMap ρ hρ K hK y
  have hv' := Jacquet.map_averageMap_of_forall_eq ρ hρ K hK ev y (ev y) horbit
  refine ⟨v', fun h => hy₀ ?_, fun g hg =>
    Compact.averageMap_mem_fixedVectors ρ hρ K hK y ⟨g, hg⟩⟩
  change ev v' = ev y at hv'
  rwa [h, map_zero, eq_comm] at hv'

end Langlands.Automorphic.DivisionHeckeClass.SplitMatrixGamma
