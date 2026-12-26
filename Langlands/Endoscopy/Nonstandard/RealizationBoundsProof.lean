import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.GoodPrimeProof
import Langlands.Endoscopy.Weighted.PairedRootScaling
import Langlands.Ngo.Nonstandard.PadicComparison
import Langlands.Ngo.PinnedKostant
import Langlands.GroupScheme.Reductive.InnerStarWeights

/-! # The numerical bounds of the characteristic-zero unit realization -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open scoped TensorProduct
open Weighted.PairedCut (pairing_rat)

section Lattice

variable (D : BasedDatum)

/-- A rational character with integral values on all cocharacters is integral. -/
theorem exists_ratMap_of_pairing (l : D.XQ)
    (h : ∀ y : D.Y, ∃ z : ℤ, D.pairing l (ratMap D.Y y) = z) :
    ∃ a : D.X, ratMap D.X a = l := by
  classical
  let b := Module.Free.chooseBasis ℤ D.X
  let bQ := b.baseChange ℚ
  have hbQ (j) : bQ j = ratMap D.X (b j) := by
    simp only [bQ, Module.Basis.baseChange_apply]
    rfl
  let y : Module.Free.ChooseBasisIndex ℤ D.X → D.Y :=
    fun k => D.datum.toLinearMap.flip.toPerfPair.symm (b.coord k)
  have hy (j k) : D.datum.toLinearMap (b j) (y k) = if j = k then 1 else 0 := by
    simp only [y, LinearMap.apply_toPerfPair_flip, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  choose z hz using fun k => h (y k)
  have hrepr (k) : bQ.repr l k = z k := by
    rw [← hz k]
    conv_rhs => rw [← bQ.sum_repr l]
    simp [map_sum, hbQ, pairing_rat, hy]
  refine ⟨∑ k, z k • b k, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← bQ.sum_repr l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, hrepr, hbQ, ← Int.cast_smul_eq_zsmul ℚ]

/-- When the coroots span the cocharacters, integrality on the coroots suffices. -/
theorem pairing_int_of_coroots (hD : D.datum.corootSpan ℤ = ⊤) (l : D.XQ)
    (h : ∀ i, ∃ z : ℤ, D.pairing l (ratMap D.Y (D.datum.coroot i)) = z) (y : D.Y) :
    ∃ z : ℤ, D.pairing l (ratMap D.Y y) = z := by
  have hy : y ∈ D.datum.corootSpan ℤ := hD ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => exact ⟨0, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hx'
    exact ⟨a + a', by simp [ha, ha']⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨c * a, ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, map_smul, ha, smul_eq_mul]
    push_cast
    ring

end Lattice

/-- An element whose multiple by a `p`-adic unit lies in a `ℤ_p`-submodule lies in it. -/
theorem mem_span_of_nsmul {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℤ_[p] (ℚ_[p] ⊗[ℚ] V)) {c : ℕ} (hc : ¬ p ∣ c) {v : V}
    (h : (1 : ℚ_[p]) ⊗ₜ[ℚ] (c • v) ∈ S) : (1 : ℚ_[p]) ⊗ₜ[ℚ] v ∈ S := by
  obtain ⟨u, hu⟩ : IsUnit (c : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr hc))
  have e : (1 : ℚ_[p]) ⊗ₜ[ℚ] (c • v) = (c : ℤ_[p]) • ((1 : ℚ_[p]) ⊗ₜ[ℚ] v) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℚ ℚ_[p] V 1) c v
  rw [e, ← hu] at h
  have := S.smul_mem (↑u⁻¹ : ℤ_[p]) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

/-- The product of the denominators clears every denominator. -/
theorem exists_int_prod_den {ι : Type*} [Fintype ι] (b : ι → ℚ) (k : ι) :
    ∃ z : ℤ, ((∏ j, (b j).den : ℕ) : ℚ) * b k = z := by
  classical
  refine ⟨(b k).num * ∏ j ∈ Finset.univ.erase k, ((b j).den : ℤ), ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  push_cast
  rw [mul_comm ((b k).den : ℚ), mul_assoc, mul_comm _ (b k), ← Rat.mul_den_eq_num, mul_comm]

/-- The product of the numerators of positive rationals clears every inverse. -/
theorem exists_int_prod_num {ι : Type*} [Fintype ι] (b : ι → ℚ) (hb : ∀ j, 0 < b j) (k : ι) :
    ∃ z : ℤ, ((∏ j, (b j).num.natAbs : ℕ) : ℚ) * (b k)⁻¹ = z := by
  classical
  have hn (j) : (((b j).num.natAbs : ℕ) : ℚ) = (b j).num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr (hb j)).le]
  refine ⟨(b k).den * ∏ j ∈ Finset.univ.erase k, (b j).num, ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  push_cast
  simp only [hn]
  have hk : (b k).num = b k * (b k).den := (Rat.mul_den_eq_num (b k)).symm
  rw [hk, mul_comm (b k * _), mul_assoc, mul_comm (b k), mul_assoc, mul_inv_cancel₀ (hb k).ne',
    mul_one, mul_comm]

/-- A prime dividing no factor does not divide the product. -/
theorem not_dvd_prod {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime) (f : ι → ℕ)
    (h : ∀ j, ¬ p ∣ f j) : ¬ p ∣ ∏ j, f j := by
  intro hd
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp.prime f).mp hd
  exact h j hj

/-- If the push of coroots scales each coroot by a positive `p`-adic unit and the
coroots span both cocharacter lattices, the two character lattices agree over `ℤ_p`. -/
theorem latticeCompatible_of_coroots {A B : BasedDatum} (ψ : Isogeny A B) (τ : B.I ≃ A.I)
    (b : B.I → ℚ) (hA : A.datum.corootSpan ℤ = ⊤) (hB : B.datum.corootSpan ℤ = ⊤)
    (hc : ∀ i, ψ.push (ratMap A.Y (A.datum.coroot (τ i))) = b i • ratMap B.Y (B.datum.coroot i))
    (p : ℕ) [hp : Fact p.Prime] (hb : ∀ i, 0 < b i ∧ RatPrimeUnit p (b i)) :
    ψ.LatticeCompatible p := by
  classical
  have := Fintype.ofFinite B.I
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    set c := ∏ j, (b j).den
    have hcp : ¬ p ∣ c := not_dvd_prod hp.out _ fun j => (hb j).2.2
    obtain ⟨a, ha⟩ := exists_ratMap_of_pairing A (c • ψ.pull (ratMap B.X x))
      (pairing_int_of_coroots A hA _ fun i => by
        obtain ⟨z, hz⟩ := exists_int_prod_den b (τ.symm i)
        refine ⟨z * B.datum.toLinearMap x (B.datum.coroot (τ.symm i)), ?_⟩
        have e := hc (τ.symm i)
        rw [Equiv.apply_symm_apply] at e
        rw [map_nsmul, LinearMap.smul_apply, ψ.transpose, e, map_smul, pairing_rat, nsmul_eq_mul, smul_eq_mul,
          ← mul_assoc, hz]
        push_cast
        ring)
    apply mem_span_of_nsmul _ hcp
    rw [← ha]
    exact Submodule.subset_span ⟨a, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    set c := ∏ j, (b j).num.natAbs
    have hcp : ¬ p ∣ c := not_dvd_prod hp.out _ fun j => (hb j).2.1
    obtain ⟨x, hx⟩ := exists_ratMap_of_pairing B (c • ψ.pull.symm (ratMap A.X a))
      (pairing_int_of_coroots B hB _ fun i => by
        obtain ⟨z, hz⟩ := exists_int_prod_num b (fun j => (hb j).1) i
        refine ⟨z * A.datum.toLinearMap a (A.datum.coroot (τ i)), ?_⟩
        have e : ratMap B.Y (B.datum.coroot i) =
            (b i)⁻¹ • ψ.push (ratMap A.Y (A.datum.coroot (τ i))) := by
          rw [hc, smul_smul, inv_mul_cancel₀ (hb i).1.ne', one_smul]
        rw [e, map_smul, map_nsmul, LinearMap.smul_apply, ← ψ.transpose, LinearEquiv.apply_symm_apply, pairing_rat,
          nsmul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_assoc, hz]
        push_cast
        ring)
    apply mem_span_of_nsmul _ hcp
    have e : c • ratMap A.X a = ψ.pull (ratMap B.X x) := by
      rw [hx, map_nsmul, LinearEquiv.apply_symm_apply]
    rw [e]
    exact Submodule.subset_span ⟨x, rfl⟩

section Rank

/-- The Coxeter bound of a based datum is bounded in terms of the rank of its
character lattice. -/
theorem coxeterBound_le_rank (D : BasedDatum) {n : ℕ} (hn : Module.finrank ℤ D.X ≤ n) :
    Langlands.Ngo.coxeterBound D.base ≤ n * (n * Weighted.minorBound n * 4) + 1 := by
  have hY : Module.finrank ℤ D.Y = Module.finrank ℤ D.X :=
    (Module.finrank_of_isPerfPair D.datum.toLinearMap).symm
  let eI := Finite.equivFin D.I
  let eX := (Module.finBasisOfFinrankEq ℤ D.X rfl).equivFun
  let eY := (Module.finBasisOfFinrankEq ℤ D.Y hY).equivFun
  rw [← Langlands.Ngo.coxeterBound_map
    (Weighted.ContractedAdNilpotence.mapEquiv D.datum eI eX eY) D.base]
  exact Weighted.coxeterBound_le (D.datum.map eI eX eY) hn _

end Rank

/-- The numerical conditions on the residue characteristic. -/
theorem realizationBounds : RealizationBoundsStatement := by
  intro n
  refine ⟨Weighted.eventualBound n, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb
  have hprime : (ringChar (LocalField.ResidueField F)).Prime :=
    CharP.prime_ringChar (LocalField.ResidueField F)
  have : Fact (ringChar (LocalField.ResidueField F)).Prime := ⟨hprime⟩
  obtain ⟨h2, hw⟩ := Weighted.good_of_eventualBound hprime hp
  have hlat : T.j.LatticeCompatible (ringChar (LocalField.ResidueField F)) :=
    latticeCompatible_of_coroots T.j T.τ T.b
      (A.pin.corootSpan_eq_top_of_simplyConnected T.sc₁)
      (B.pin.corootSpan_eq_top_of_simplyConnected T.sc₂) T.coroots _ hb
  have hm : 0 < Weighted.minorBound n := by unfold Weighted.minorBound; positivity
  have hcA := coxeterBound_le_rank A.datum hA
  have hcB := coxeterBound_le_rank B.datum hB
  unfold Weighted.eventualBound at hp
  refine ⟨h2, hw, hlat, (Langlands.Ngo.Nonstandard.padicComparison T.j _).mpr hlat,
    Or.inr ?_, Or.inr ?_⟩ <;> omega

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
