import Langlands.Algebra.AdjointExponential
import Langlands.Algebra.HarishChandra.ShiftedCartanProjection
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.Algebra.LieEnvelopingEquiv

/-! # Transport of shifted Verma congruences by root reflections -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule Langlands.Algebra.LieEnvelopingEquiv
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

private theorem enveloping_trans (E F : L ≃ₗ⁅ℂ⁆ L) (u : U) :
    enveloping (E.trans F) u = enveloping F (enveloping E u) := by
  have h : (enveloping (E.trans F)).toAlgHom =
      (enveloping F).toAlgHom.comp (enveloping E).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro y
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgEquiv.coe_toAlgHom,
      AlgHom.comp_apply, enveloping_generator, LieEquiv.trans_apply]
  exact DFunLike.congr_fun h u

private theorem nilpotentAdjointExp_fixes_center [FiniteDimensional ℂ L] (x : L)
    (hx : IsNilpotent (ad ℂ L x)) (z : Subalgebra.center ℂ U) :
    enveloping (nilpotentAdjointExp x hx) z.val = z.val := by
  let b := Module.finBasis ℂ L
  let : Module ℚ (Module.End ℂ L) := Module.compHom _ (algebraMap ℚ ℂ)
  let : NormedAlgebra ℚ (Matrix (Fin (Module.finrank ℂ L)) (Fin (Module.finrank ℂ L)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let A := LinearMap.toMatrixAlgEquiv b
  obtain ⟨F, hF, hz⟩ := exists_exp_ad_lift b x
  change A F.toLinearMap = NormedSpace.exp (A (ad ℂ L x)) at hF
  have hlin : (nilpotentAdjointExp x hx).toLieHom.toLinearMap =
      IsNilpotent.exp (ad ℂ L x) :=
    LinearMap.ext (nilpotentAdjointExp_apply x hx)
  have hEq : (nilpotentAdjointExp x hx).toLieHom = F := by
    suffices h : (nilpotentAdjointExp x hx).toLieHom.toLinearMap = F.toLinearMap from
      LieHom.ext (LinearMap.congr_fun h)
    apply A.injective
    obtain ⟨n, hn⟩ := hx
    have hn' : A (ad ℂ L x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    rw [hF, hlin, IsNilpotent.exp_eq_sum hn, NormedSpace.exp_eq_tsum_rat]
    change _ = ∑' i : ℕ, (i.factorial : ℚ)⁻¹ • A (ad ℂ L x) ^ i
    rw [tsum_eq_sum (s := Finset.range n), map_sum]
    · simp only [map_rat_smul, map_pow]
    · intro i hi
      rw [pow_eq_zero_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)) hn', smul_zero]
  change LieEnvelopingEquiv.map (nilpotentAdjointExp x hx).toLieHom z.val = z.val
  rw [hEq]
  exact hz z.val (fun a => (Subalgebra.mem_center_iff.mp z.2 a).symm)

variable (E : L ≃ₗ⁅ℂ⁆ L) (T : H ≃ₗ[ℂ] H) (hE : ∀ y : H, E (y : L) = (T y : L))

include hE in
private theorem mem_weightSpace_mapCartan {χ : H → ℂ} {y : L}
    (hy : y ∈ weightSpace L χ) : E y ∈ weightSpace L (χ ∘ T.symm) := by
  apply (mem_weightSpace _ _).mpr
  intro h
  have hh : E ((T.symm h : H) : L) = (h : L) := by simp [hE]
  have hw : ⁅(T.symm h : L), y⁆ = χ (T.symm h) • y := (mem_weightSpace _ _).mp hy (T.symm h)
  change ⁅(h : L), E y⁆ = χ (T.symm h) • E y
  rw [← hh, ← E.map_lie, hw, map_smul]

namespace WeightBasis

/-- Transport a root basis by an automorphism preserving the Cartan. -/
def mapCartan (B : WeightBasis H) : WeightBasis H where
  n := B.n
  b := B.b.map E.toLinearEquiv
  w := fun i => (B.w i).comp T.symm.toLinearMap
  mem := fun i => mem_weightSpace_mapCartan E T hE (B.mem i)
  line := by
    intro i j hi hij
    apply B.line i j
    · intro hz
      apply hi
      funext y
      exact congrFun hz (T.symm y)
    · ext y
      have h := DFunLike.congr_fun hij (T y)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h

theorem rho_mapCartan (B : WeightBasis H) (X : H) :
    (B.mapCartan E T hE).rho (T X) = (B.rho X).comp T.symm.toLinearMap := by
  have hIndices :
      Finset.univ.filter (fun i : Fin B.n => 0 < ((B.mapCartan E T hE).w i (T X)).re) =
        Finset.univ.filter (fun i : Fin B.n => 0 < (B.w i X).re) :=
    Finset.filter_congr fun i _ => by simp [mapCartan]
  change (2 : ℂ)⁻¹ •
      (∑ i ∈ Finset.univ.filter (fun i : Fin B.n => 0 < ((B.mapCartan E T hE).w i (T X)).re),
        (B.w i).comp T.symm.toLinearMap) = _
  rw [hIndices]
  ext y
  simp [rho, LinearMap.sum_apply]

include hE in
theorem isRealRegular_mapCartan (B : WeightBasis H) {X : H}
    (hX : IsRealRegular H X) : IsRealRegular H (T X) := by
  rw [(B.mapCartan E T hE).isRealRegular_iff]
  intro i hi
  have hne : ⇑(B.w i) ≠ 0 := by
    intro h
    apply hi
    funext y
    exact congrFun h (T.symm y)
  simpa [mapCartan] using (B.isRealRegular_iff X).mp hX i hne

end WeightBasis

include hE in
private theorem enveloping_mem_vermaIdeal {X : H} (lam : H →ₗ[ℂ] ℂ) {u : U}
    (hu : u ∈ vermaIdeal H X lam) :
    enveloping E u ∈ vermaIdeal H (T X) (lam.comp T.symm.toLinearMap) := by
  let R := vermaIdeal H (T X) (lam.comp T.symm.toLinearMap)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hu
  clear hu
  rw [map_add]
  apply R.add_mem
  · have hpos : positiveRootSubmodule H X ≤
        (positiveRootSubmodule H (T X)).comap E.toLinearEquiv.toLinearMap := by
      refine iSup₂_le fun χ hχ y hy => ?_
      exact (le_iSup₂_of_le
        (f := fun (χ' : H → ℂ) (_ : 0 < (χ' (T X)).re) => (weightSpace L χ' : Submodule ℂ L))
        (χ ∘ T.symm) (by simpa using hχ) le_rfl) (mem_weightSpace_mapCartan E T hE hy)
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, v, rfl⟩ := hy
      rw [map_mul, enveloping_generator]
      exact positive_mul_mem_vermaIdeal _ _ (hpos hx) _
    | zero => rw [map_zero]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact R.smul_mem a hx
  · induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, v, rfl⟩ := hy
      rw [map_mul, map_sub, enveloping_generator, hE, AlgEquiv.commutes]
      simpa using cartan_mul_mem_vermaIdeal (T X) (lam.comp T.symm.toLinearMap) (T h) (enveloping E v)
    | zero => rw [map_zero]; exact R.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact R.smul_mem a hx

variable [FiniteDimensional ℂ L] (hC : IsSplitCartan H)

include hC in
/-- A polynomial giving the shifted Verma scalars in one positive system is
invariant under all root reflections. -/
theorem invariant_of_shiftedVermaCongruence (B : WeightBasis H) {X : H}
    (hX : IsRealRegular H X) (z : Subalgebra.center ℂ U) (q : SymmetricAlgebra ℂ H)
    (hq : ∀ Λ : H →ₗ[ℂ] ℂ, z.val - algebraMap ℂ U (SymmetricAlgebra.lift Λ q) ∈
        vermaIdeal H X (Λ + B.rho X)) :
    ∀ (s : rootReflectionGroup H) (Λ : H →ₗ[ℂ] ℂ),
      SymmetricAlgebra.lift (s.val Λ) q = SymmetricAlgebra.lift Λ q := by
  intro s
  rcases s with ⟨s, hs⟩
  unfold rootReflectionGroup at hs
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨α, h, e, f, he, hf, hef, hα, hs⟩ := hs
    obtain ⟨E, hE, heN, hfN, hEf⟩ := hC.exists_reflection_lieEquiv he hf hef hα
    let T := cartanReflection α h hα
    have hCartan (y : H) : E (y : L) = (T y : L) := hE y
    have hFix : enveloping E z.val = z.val := by
      rw [hEf, enveloping_trans, enveloping_trans]
      rw [nilpotentAdjointExp_fixes_center e heN z, nilpotentAdjointExp_fixes_center (-f) hfN z,
        nilpotentAdjointExp_fixes_center e heN z]
    have hTX := B.isRealRegular_mapCartan E T hCartan hX
    intro Λ
    have hDual : s Λ = Λ.comp T.symm.toLinearMap := by
      have hInv (y : H) : T.symm y = T y := by
        apply T.injective
        rw [LinearEquiv.apply_symm_apply]
        change y = (y - α y • h) - α (y - α y • h) • h
        simp only [map_sub, map_smul, smul_eq_mul, hα]
        module
      rw [hs]
      ext y
      change Λ y - Λ h * α y = Λ (T.symm y)
      rw [hInv]
      change Λ y - Λ h * α y = Λ (y - α y • h)
      simp [mul_comm]
    have hi := enveloping_mem_vermaIdeal E T hCartan (Λ + B.rho X) (hq Λ)
    rw [map_sub, hFix, AlgEquiv.commutes] at hi
    have hWeight : (Λ + B.rho X).comp T.symm.toLinearMap = s Λ + B.rho (T X) := by
      rw [← (B.mapCartan E T hCartan).rho_eq B (T X), B.rho_mapCartan, hDual]
      rfl
    rw [hWeight] at hi
    exact eq_of_sub_mem_vermaIdeal hC hTX _ _ (B.sub_mem_vermaIdeal_rho hC hX hTX _ z.2 (hq (s Λ))) hi
  | one => intro Λ; rfl
  | mul s t _ _ hs ht =>
    intro Λ
    exact (hs (t Λ)).trans (ht Λ)
  | inv s _ hs =>
    intro Λ
    change SymmetricAlgebra.lift (s.symm Λ) q = SymmetricAlgebra.lift Λ q
    simpa only [LinearEquiv.apply_symm_apply] using (hs (s.symm Λ)).symm

end Langlands.Algebra.HarishChandra
