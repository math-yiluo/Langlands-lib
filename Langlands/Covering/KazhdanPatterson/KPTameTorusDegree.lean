import Langlands.Covering.KazhdanPatterson.KPRankTwoTorusDegree
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameTorusQuotient
import Langlands.Covering.KazhdanPatterson.KPTameTupleSeries

/-! # Degree and central trace of tame torus induction under coprimality -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} [NeZero n] {c : ℤ}
  (hgcd : Int.gcd (n : ℤ) ((r : ℤ) * (1 + 2 * c) - 1) = 1)

include hgcd in
omit [NeZero n] in
theorem kpWhittakerLattice_dvd_of_coprime {x : Fin r → ℤ}
    (hx : x ∈ kpWhittakerLattice r n c) (i : Fin r) : (n : ℤ) ∣ x i := by
  have hs : (n : ℤ) ∣ (∑ j, x j) - (r : ℤ) * ((2*c+1) * ∑ j, x j) := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using Finset.dvd_sum (s := Finset.univ) (fun j _ => hx j)
  have hd : (n : ℤ) ∣ ∑ j, x j := by
    apply (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).dvd_of_dvd_mul_left
    convert dvd_neg.mpr hs using 1
    ring
  exact (dvd_sub_left (dvd_mul_of_dvd_right hd (2*c+1))).mp (hx i)

/-- With coprime center degree the Whittaker classes are independent residues. -/
def kpResiduesEquivWhittaker (h : Int.gcd (n : ℤ) ((r : ℤ) * (1 + 2 * c) - 1) = 1) :
    (Fin r → ZMod n) ≃ KPWhittakerLatticeQuotient r n c :=
  Equiv.ofBijective (fun a => kpWhittakerLatticeClass r n c fun j => (a j).val) (by
    constructor
    · intro a b hab
      funext i
      have hd := kpWhittakerLattice_dvd_of_coprime h
        ((kpWhittakerLatticeClass_eq_iff _ _).mp hab) i
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hd
      simp only [Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
        sub_eq_zero] at he
      exact he.symm
    · intro y
      obtain ⟨x, rfl⟩ := kpWhittakerLatticeClass_surjective y
      refine ⟨fun i => (x i : ZMod n), (kpWhittakerLatticeClass_eq_iff _ _).mpr ?_⟩
      apply mem_kpWhittakerLattice_of_dvd
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Pi.sub_apply, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])

namespace KPPrincipalSeriesCharacter
variable {s : ℕ} (hcop : Int.gcd (n : ℤ) (((s+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)

include hcop hn in
theorem tame_torus_finrank (hP : P.subgroup = kpTameInducingSubgroup σ c) :
    letI := D.topology
    Module.finrank ℂ P.torusRepresentation.obj.obj = n ^ (s + 1) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  let : NonarchimedeanGroup (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (singletons (s + 1)) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (singletons (s + 1)) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (singletons (s + 1)) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have hInj := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)) P.character
    P.coefficient (hN.le_of_isLagrangian hLag)
  have : P.subgroup.FiniteIndex := P.subgroup_finiteIndex hn
  let e := smoothInducedLagrangianEquiv hN hLag P.character hInj P.continuous_character
  refine e.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank ℂ (Representation.coindV P.subgroup.subtype
    (characterRepresentation P.character)) = _
  rw [BushnellKutzko.finrank_coind_of_finiteIndex, Module.finrank_self, mul_one]
  rw [hP]
  exact (Nat.card_congr ((kpWhittakerTameTorusQuotientEquiv c σ).trans
    (kpResiduesEquivWhittaker hcop).symm)).trans (by simp [ZMod.card])

include hcop hn in
theorem tame_torus_trace (hP : P.subgroup = kpTameInducingSubgroup σ c)
    (z : Subgroup.center (leviPreimage (singletons (s + 1)) σ)) :
    letI := D.topology
    LinearMap.trace ℂ P.torusRepresentation.obj.obj (P.torusRepresentation.obj.representation z.val) =
      (n : ℂ) ^ (s + 1) * (P.centralCharacter z : ℂ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj := P.finiteDimensional_torusRepresentation hn
  have he : P.torusRepresentation.obj.representation z.val = (P.centralCharacter z : ℂ) •
      (1 : Module.End ℂ P.torusRepresentation.obj.obj) :=
    LinearMap.ext (P.torusRepresentation_apply_center z)
  rw [he, map_smul, LinearMap.trace_one, smul_eq_mul, tame_torus_finrank hcop P hn hP,
    Nat.cast_pow, mul_comm]

end KPPrincipalSeriesCharacter

/-- On a diagonal power the central trace of the tame inducing representation
is the product of the linear characters multiplied by its degree. -/
theorem IsKPTameTupleSeries.torus_trace
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {P : KPPrincipalSeriesCharacter σ D ε} (hn : (n : F) ≠ 0)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p} {e : E.Carrier ≃+* F}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
    {z : Fin (r+1) → ℂˣ} (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (hcop : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1) (t : Fin (r+1) → Fˣ) :
    letI := D.topology
    LinearMap.trace ℂ P.torusRepresentation.obj.obj
      (P.torusRepresentation.obj.representation (kpTorusPowerSection σ H c n hA hσ t).val) =
      (n : ℂ) ^ (r+1) * ∏ j, (kpTransportCharacter E e (z j) (t j) : ℂ) := by
  let := D.topology
  rw [P.tame_torus_trace hcop hn hP.1.1, hP.2]
  simp [kpTupleCharacter, Units.coe_prod]

end Langlands.KazhdanPatterson
