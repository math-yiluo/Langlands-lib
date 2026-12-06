import Langlands.Covering.GlobalMetaplecticTensorProductStatements
import Langlands.Automorphic.CuspidalDeterminantMultiplier

/-! # Block cuspidality of the global metaplectic induced functions -/

universe u v

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic

namespace Langlands.Covering.GenuineAutomorphic

section BlockRestriction

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v}
  [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}

omit [TopologicalSpace E] in
private theorem coe_coveredBlockProduct_mulSingle (i : Fin B.length)
    (x : coveredBlockRationalPowerSubgroup p B n s hs i) :
    (coveredBlockProduct p B n s hs (Pi.mulSingle i x) : coveredLevi p B) =
      ((x : coveredBlock p B i) : coveredLevi p B) := by
  rw [coe_coveredBlockProduct, List.ofFn_eq_map]
  rw [List.prod_map_eq_pow_single i _ (by
    intro j hji _
    rw [Pi.mulSingle_eq_of_ne hji]
    rfl)]
  simp

/-- Every translated induced function agrees on `H_i` with a function from the `i`-th space. -/
private theorem exists_blockSlice
    {V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)} {Φ : coveredLevi p B → ℂ}
    (hΦ : Φ ∈ metaplecticInducedFunctions p B n s hs V) (i : Fin B.length)
    (y : coveredLevi p B) :
    ∃ φ ∈ V i, ∀ x : coveredBlockRationalPowerSubgroup p B n s hs i,
      φ x = Φ (((x : coveredBlock p B i) : coveredLevi p B) * y) := by
  let H := coveredBlockRationalPowerSubgroup p B n s hs
  let blockTuple := Pi.mulSingle (M := fun j => H j) i
  let restrict := LinearMap.funLeft ℂ ℂ blockTuple
  have hspan : blockRestrictionTensor p B n s hs V ≤
      (blockRestriction p B n s hs i (V i)).comap restrict := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨φ, hφ, rfl⟩
    let c : ℂ := ∏ j ∈ Finset.univ.erase i, φ j 1
    change (fun x => ∏ j, φ j (blockTuple x j)) ∈ blockRestriction p B n s hs i (V i)
    have heq : (fun x => ∏ j, φ j (blockTuple x j)) = c • φ i := by
      funext x
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [blockTuple, Pi.mulSingle_eq_same, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq]
    exact (blockRestriction p B n s hs i (V i)).smul_mem c (hφ i)
  have htranslate := ((mem_leviInducedFunctions _ _ _).mp hΦ).2.2.2 y
  have htensor := (mem_metaplecticTensorRestriction p B n s hs V _).mp htranslate
  obtain ⟨φ, hφ, heq⟩ := hspan htensor
  refine ⟨φ, hφ, fun x => ?_⟩
  have hx := congrFun heq x
  change φ x = Φ ((coveredBlockProduct p B n s hs (Pi.mulSingle i x) : coveredLevi p B) * y) at hx
  rwa [coe_coveredBlockProduct_mulSingle] at hx

end BlockRestriction

/-- The cuspidal computation of Takeda (2017), Proposition 3.14, for the standard maximal
block parabolic subgroups of each factor of the Levi. -/
theorem metaplecticInducedFunctionsCuspidal : MetaplecticInducedFunctionsCuspidalStatement.{u, v} := by
  intro K _ _ _ r E _ _ _ p B n s hs U V hV Φ hΦ i m
  let ψ : coveredBlock p B i → ℂ := fun x => Φ ((x : coveredLevi p B) * m)
  change ψ ∈ cuspidalFunctionsImage (U i)
  have hc : Continuous ψ :=
    ((mem_leviInducedFunctions _ _ _).mp hΦ).1.comp (continuous_subtype_val.mul continuous_const)
  have exists_cuspidalSlice (y : coveredLevi p B) :
      ∃ φ : rationalInvariantFunctions (coveredBlockRationalLift p B s hs i),
        IsCuspidal (U i) φ ∧ ∀ x : coveredBlockRationalPowerSubgroup p B n s hs i,
          (φ : C(coveredBlock p B i, ℂ)) x =
            Φ (((x : coveredBlock p B i) : coveredLevi p B) * y) := by
    obtain ⟨f, hf, heq⟩ := exists_blockSlice hΦ i y
    obtain ⟨φ, hφ, rfl⟩ := hV i hf
    exact ⟨φ, hφ, heq⟩
  have hψ : IsRationalInvariant (coveredBlockRationalLift p B s hs i) ψ := by
    intro γ x
    obtain ⟨φ, _, hφ⟩ := exists_cuspidalSlice ((x : coveredLevi p B) * m)
    have hγ : coveredBlockRationalLift p B s hs i γ ∈
        coveredBlockRationalPowerSubgroup p B n s hs i :=
      le_sup_left (a := (coveredBlockRationalLift p B s hs i).range) ⟨γ, rfl⟩
    calc
      ψ (coveredBlockRationalLift p B s hs i γ * x) =
          (φ : C(coveredBlock p B i, ℂ)) (coveredBlockRationalLift p B s hs i γ) := by
        simpa only [ψ, Subgroup.coe_mul, mul_assoc] using (hφ ⟨_, hγ⟩).symm
      _ = (φ : C(coveredBlock p B i, ℂ)) 1 := by
        simpa only [mul_one] using (mem_rationalInvariantFunctions _ _).mp φ.property γ 1
      _ = ψ x := by simpa only [ψ, Subgroup.coe_one, one_mul] using hφ 1
  refine (mem_cuspidalFunctionsImage_iff (U i) hc hψ).mpr ?_
  intro a b h ha hb
  funext x
  obtain ⟨φ, hφc, hφ⟩ := exists_cuspidalSlice ((x : coveredLevi p B) * m)
  have hterm : constantTerm (U i) h (toRationalInvariantFunction hc hψ) x =
      constantTerm (U i) h φ 1 := by
    rw [constantTerm_apply, constantTerm_apply]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro X
    let u := (U i).lift h (Multiplicative.ofAdd (matrixLift X))
    have hu : u ∈ coveredBlockRationalPowerSubgroup p B n s hs i := by
      apply le_sup_right (b := coveredBlockPowerSubgroup p B n i)
      change Matrix.GeneralLinearGroup.det (coveredBlockProjection p B i u) ∈
        (powMonoidHom (α := Ideles K) n).range
      rw [(U i).isUnipotentLift h (matrixLift X), determinant_blockUnipotent]
      exact one_mem _
    change ψ (u * x) = (φ : C(coveredBlock p B i, ℂ)) (u * 1)
    simpa only [ψ, Subgroup.coe_mul, mul_assoc, mul_one] using (hφ ⟨u, hu⟩).symm
  simp only [hterm, hφc a b h ha hb, Pi.zero_apply]

end Langlands.Covering.GenuineAutomorphic
