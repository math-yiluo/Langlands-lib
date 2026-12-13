import Langlands.Covering.KazhdanPatterson.KPSphericalRootRecursion
import Langlands.Covering.KazhdanPatterson.KPSphericalModelRealization

/-! # Simple-reflection recursion for the tame cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor GeneralLinear.TorusConjugateIntegral
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective sectionMap
  projection_sectionMap range_inl_eq_ker_projection)
open ValuativeRel
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)

local notation "v" => valuation F
local notation "K" => integralSubgroup (FML.ringOfIntegers F) m
local notation "Zt" => Subgroup.center σ.Extension
variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (χt : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)

/-- Coefficient of the commutator of a one-coordinate unit and the simple root torus. -/
def kpRootCommutator (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
    (i j : Fin (m+1)) (u x : Fˣ) : rootsOfUnity n F :=
  σ (diagonalUnits (Pi.mulSingle i u), diagonalUnits (kpRankOneDiagonal i j x)) *
    (σ (diagonalUnits (kpRankOneDiagonal i j x), diagonalUnits (Pi.mulSingle i u)))⁻¹

include hH hn1 hσ hn in
lemma kpRootCommutator_eq {i j : Fin (m+1)} (h : i.val + 1 = j.val)
    {u : Fˣ} (hu : u ∈ FML.unitGroup F) (x : Fˣ) :
    kpRootCommutator σ i j u x = H u x := by
  have h1 : FML.ord F ((-1 : Fˣ) : F) = ((0 : ℤ) : WithTop ℤ) := by
    rw [Units.val_neg, Units.val_one, FML.ord_neg, FML.ord_one]; rfl
  have ha := (hilbert_forall_unitGroup_eq_one_iff hζ hH
    (natCast_residue_ne_zero_of_abs_eq_one hn hn1) _ h1).mpr (dvd_zero _) u hu
  have hb : H u (-1) = 1 := by rw [hilbert_swap hζ hH, ha, inv_one]
  rw [kpRootCommutator, hσ, hσ, torusPairing_mulSingle_kpRankOneDiagonal h,
    torusPairing_kpRankOneDiagonal_mulSingle h, ha, hb, one_zpow, mul_one, inv_one, mul_one]


/-- The tame Hilbert symbol detects every shell off the power lattice. -/
theorem kpCover_rootObstruction : (kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr).HasRootObstruction := by
  let M := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr
  intro i j h x e he hne
  have hn' := mt (hilbert_forall_unitGroup_eq_one_iff hζ hH
    (natCast_residue_ne_zero_of_abs_eq_one hn hn1) x he).mp hne
  push Not at hn'
  obtain ⟨u, hu, hx⟩ := hn'
  let d : Fin (m+1) → Fˣ := Pi.mulSingle i u
  have hd : diagonalUnits d ∈ K := by
    rw [integralSubgroup_eq_entrywise, diagonalUnits_mem_integralSubgroup_iff]
    exact mulSingle_mem_unitGroup i hu
  let β := kpRootCommutator σ i j u x
  refine ⟨d, hd, ⟨inl σ β, σ.inl_mem_center β⟩, ?_, ?_⟩
  · let k := M.κ ⟨_, hd⟩
    let t := M.rootTorus h x
    have hk : k.right = diagonalUnits d := M.proj_κ _
    have ht : t.right = diagonalUnits (kpRankOneDiagonal i j x) := M.proj_rootTorus h x
    have hp : k.right * t.right = t.right * k.right := by
      rw [hk, ht, ← map_mul, ← map_mul, mul_comm]
    have hc := centralExtension_mul_eq_inl_mul σ hp
    rw [hk, ht] at hc
    change k * t * k⁻¹ = inl σ β * t
    rw [hc, mul_assoc, mul_inv_cancel_right]
    rfl
  · change χt ⟨inl σ β, σ.inl_mem_center β⟩ ≠ 1
    rw [hε]
    intro heq
    have hb : kpRootCommutator σ i j u x = 1 := ε.property (heq.trans (map_one ε.val).symm)
    rw [kpRootCommutator_eq (hn := hn) hζ hn1 H c hH hσ h hu, hilbert_swap hζ hH, inv_eq_one] at hb
    exact hx hb

/-- The permutation averages for the tame cover satisfy the spherical recursion. -/
theorem kpCover_recursion : (kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr).HasSphericalRecursion := by
  apply CoverSphericalModel.recursion_of_torus _ (ord_eq_one_of_isUniformizingElement hϖ)
  · intro b a d hd
    change kpSphericalTorus H c hA hσ ϖ b * a = a * kpSphericalTorus H c hA hσ ϖ b
    rw [kpSphericalTorus_apply]
    exact sectionMap_diagonalUnits_pow_comm H c hA hσ _
      ⟨a, mem_leviPreimage_of_projection_eq_diagonalUnits hd⟩
  · exact kpCover_rootObstruction hD hζ hn1 hA H c hH hσ hϖ ε χt hε hunr

end Langlands.KazhdanPatterson
