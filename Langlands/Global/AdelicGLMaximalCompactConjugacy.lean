import Langlands.Global.AdelicBlockEisensteinGeometry
import Langlands.Global.AdelicEisensteinRootHyperplaneCompactReduction
import Langlands.Global.FiniteAdelicGL.CompactConjugateIntegral
import Langlands.Global.FiniteAdelicGL.RestrictedProduct

/-! # Conjugacy to the standard maximal compact of adelic `GL(n)` -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

namespace FiniteAdelicGL

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

private theorem eventually_compact_localIntegral (H : Subgroup (FiniteAdelicGL F n))
    (hH : IsCompact (H : Set (FiniteAdelicGL F n))) :
    ∀ᶠ v in Filter.cofinite, ∀ h ∈ H, localProjection F n v h ∈ localIntegral F n v := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let U : Subgroup H := (standardIntegral F n).toSubgroup.subgroupOf H
  have hU : IsOpen (U : Set H) :=
    (standardIntegral F n).isOpen.preimage (continuous_subtype_val (p := (· ∈ H)))
  have : Finite (H ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  let rep : H ⧸ U → FiniteAdelicGL F n := fun q => (Quotient.out q : H).val
  have hrep : ∀ᶠ v in Filter.cofinite, ∀ q : H ⧸ U,
      localProjection F n v (rep q) ∈ localIntegral F n v :=
    Filter.eventually_all.mpr fun q => eventually_localIntegral F n (rep q)
  filter_upwards [hrep] with v hv h hh
  let q : H ⧸ U := QuotientGroup.mk ⟨h, hh⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul U ⟨h, hh⟩
  have hq : rep q = h * ((a : H) : FiniteAdelicGL F n) := by
    have h' := congrArg (fun z : H => (z : FiniteAdelicGL F n)) ha
    exact h'
  have haI : ((a : H) : FiniteAdelicGL F n) ∈ standardIntegral F n := a.property
  have hm : h = rep q * (((a : H) : FiniteAdelicGL F n))⁻¹ := by
    rw [hq, mul_inv_cancel_right]
  have hm' := congrArg (localProjection F n v) hm
  rw [map_mul, map_inv] at hm'
  exact hm' ▸ (localIntegral F n v).mul_mem (hv q)
    ((localIntegral F n v).inv_mem ((mem_standardIntegral_iff_local F n _).mp haI v))

/-- Every compact subgroup of the finite adelic general linear group is conjugate
into the subgroup of integral matrices. -/
def CompactConjugateIntoIntegralStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ) (H : Subgroup (FiniteAdelicGL F n)),
    IsCompact (H : Set (FiniteAdelicGL F n)) →
      ∃ t : FiniteAdelicGL F n, ∀ h ∈ H, t * h * t⁻¹ ∈ standardIntegral F n

theorem compactConjugateIntoIntegral : CompactConjugateIntoIntegralStatement.{u} := by
  classical
  intro F _ _ n H hH
  let Hloc (v : FinitePlace F) := H.map (localProjection F n v).toMonoidHom
  have hlocal (v : FinitePlace F) : ∃ t : FiniteLocalGL F n v,
      (∀ h ∈ Hloc v, t * h * t⁻¹ ∈ localIntegral F n v) ∧
      (Hloc v ≤ (localIntegral F n v).toSubgroup → t = 1) := by
    by_cases hI : Hloc v ≤ (localIntegral F n v).toSubgroup
    · refine ⟨1, fun h hh => ?_, fun _ => rfl⟩
      rw [one_mul, inv_one, mul_one]
      exact hI hh
    have hc : IsCompact (Hloc v : Set (FiniteLocalGL F n v)) :=
      hH.image (localProjection F n v).continuous
    obtain ⟨a, ha⟩ := exists_conj_mem_localIntegral (Hloc v) hc
    exact ⟨a⁻¹, fun h hh => by simpa only [inv_inv] using ha h hh, fun he => (hI he).elim⟩
  choose t ht htid using hlocal
  have hrestricted : ∀ᶠ v in Filter.cofinite, t v ∈ localIntegral F n v := by
    filter_upwards [eventually_compact_localIntegral H hH] with v hv
    have hI : Hloc v ≤ (localIntegral F n v).toSubgroup := by
      rintro _ ⟨x, hx, rfl⟩
      exact hv x hx
    rw [htid v hI]
    exact (localIntegral F n v).one_mem
  let b := fromRestrictedProduct F n ⟨t, hrestricted⟩
  refine ⟨b, fun h hh => (mem_standardIntegral_iff_local F n _).mpr fun v => ?_⟩
  have hb : localProjection F n v b = t v := localProjection_fromRestrictedProduct F n _ v
  rw [map_mul, map_mul, map_inv, hb]
  exact ht v _ ⟨h, hh, rfl⟩

end FiniteAdelicGL

namespace GeneralLinearGroupPoints

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "Kstd" => standardCompactPoints F n

/-- A maximal compact subgroup of adelic `GL(n)` is conjugate by an adelic point
to the standard matrix compact. -/
def AdelicGLMaximalCompactConjugacyStatement : Prop :=
  ∀ (C : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G C →
    ∃ b : AdelicGroupPoints F G, C.map (MulAut.conj b).toMonoidHom = Kstd

theorem adelicGLMaximalCompactConjugacy : AdelicGLMaximalCompactConjugacyStatement F n := by
  intro C hC
  let Cf := (finiteHomeomorph F n).toMonoidHom.comp (finite F G).toMonoidHom
  have hCf : IsCompact (C.map Cf : Set (FiniteAdelicGL F n)) :=
    hC.1.image ((finiteHomeomorph F n).continuous.comp (finite F G).continuous)
  obtain ⟨bf, hbf⟩ := FiniteAdelicGL.compactConjugateIntoIntegral F n (C.map Cf) hCf
  have hK := standardCompactPoints_isMaximalCompact F n
  obtain ⟨bInf, hbInf⟩ := infiniteAdelicMaximalCompactConjugacy F G
    (C.comap (ofInfinite F G).toMonoidHom) ((Kstd).comap (ofInfinite F G).toMonoidHom)
    (isConnectedReductive_generalLinear F (Fin n))
    hC.isMaximalCompact_comap_ofInfinite hK.isMaximalCompact_comap_ofInfinite
  let b := pair F G bInf ((finiteHomeomorph F n).symm bf)
  refine ⟨b, ((hC.map_conj b).2 Kstd hK.1 ?_).symm⟩
  rintro _ ⟨x, hx, rfl⟩
  apply (mem_standardCompactPoints_iff F _).mpr
  have hxInf : infinite F G x ∈ C.comap (ofInfinite F G).toMonoidHom := ((hC.mem_iff x).mp hx).1
  constructor
  · rw [← standardCompactPoints_comap_ofInfinite, ← hbInf]
    refine ⟨infinite F G x, hxInf, ?_⟩
    change bInf * infinite F G x * bInf⁻¹ = infinite F G (b * x * b⁻¹)
    simp only [map_mul, map_inv, b, infinite_pair]
  · change finiteHomeomorph F n (finite F G (b * x * b⁻¹)) ∈ FiniteAdelicGL.standardIntegral F n
    simp only [map_mul, map_inv, b, finite_pair, ContinuousMulEquiv.apply_symm_apply]
    exact hbf (Cf x) ⟨x, hx, rfl⟩

end GeneralLinearGroupPoints

end Langlands.Global
