import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.BaseChange.CompactCharacterBound.CharpolyFitting

noncomputable section

open LieAlgebra Module Polynomial
open Langlands.BaseChange.CompactCharacterBound

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {s : L}

local notation "Z" => adjointCentralizer (K := K) s
local notation "P" => LinearMap.range (ad K L s)

/-- The adjoint characteristic coefficient indexed by the dimension of the
    centralizer containing the parameter. -/
def adjointCentralizerCharpolyCoeff (x : Z) : K :=
  (ad K L (x : L)).charpoly.coeff (finrank K Z)

variable [IsLieAbelian (adjointCentralizer (K := K) s)]

omit [FiniteDimensional K L] in
private theorem ad_eq_zero_on_adjointCentralizer (x y : Z) :
    ad K L (x : L) (y : L) = 0 :=
  congrArg (fun z : Z => (z : L)) (trivial_lie_zero _ _ x y)

/-- The adjoint characteristic coefficient on an abelian split centralizer
    equals the transverse determinant with its characteristic-polynomial sign. -/
theorem adjointCentralizerCharpolyCoeff_eq_sign_det
    (hs : (ad K L s).IsSemisimple) (x : Z) :
    adjointCentralizerCharpolyCoeff x =
      (-1) ^ finrank K P * (adjointCentralizerTransverseAction s x).det := by
  let S := ad K L (x : L)
  let hZ (y : L) (hy : y ∈ (Z).toSubmodule) : S y ∈ (Z).toSubmodule := by
    rw [ad_eq_zero_on_adjointCentralizer x ⟨y, hy⟩]
    exact Submodule.zero_mem _
  let hP (v : L) (hv : v ∈ P) : S v ∈ P :=
    (adjointCentralizerTransverseAction s x ⟨v, hv⟩).property
  have hzero : S.restrict hZ = 0 := by
    ext y
    exact ad_eq_zero_on_adjointCentralizer x y
  have hrest : S.restrict hP = adjointCentralizerTransverseAction s x := rfl
  have hp := charpoly_eq_mul_restrict (isCompl_adjointCentralizer_range hs) S hZ hP
  rw [hzero, LinearMap.charpoly_zero, hrest] at hp
  change S.charpoly.coeff (finrank K Z) = _
  have hp' : S.charpoly = X ^ finrank K Z * (adjointCentralizerTransverseAction s x).charpoly := hp
  rw [hp', coeff_X_pow_mul']
  simp only [le_rfl, ite_true, Nat.sub_self]
  exact charpoly_coeff_zero_eq_sign_det _

/-- On the invertible transverse locus the kernel and range of the new
    adjoint endomorphism are the original centralizer and transverse space. -/
theorem adjoint_ker_range_eq_of_isUnit_transverse
    (hs : (ad K L s).IsSemisimple) (x : Z)
    (hx : IsUnit (adjointCentralizerTransverseAction s x)) :
    (ad K L (x : L)).ker = (Z).toSubmodule ∧ (ad K L (x : L)).range = P := by
  let S := ad K L (x : L)
  let T := adjointCentralizerTransverseAction s x
  let e := (Z).toSubmodule.prodEquivOfIsCompl P (isCompl_adjointCentralizer_range hs)
  have hsplit (y : L) : ((e.symm y).1 : L) + ((e.symm y).2 : L) = y := e.apply_symm_apply y
  have hact (y : L) : S y = (T (e.symm y).2 : L) := by
    nth_rw 1 [← hsplit y]
    rw [map_add, ad_eq_zero_on_adjointCentralizer x (e.symm y).1, zero_add]
    rfl
  have hTinj : Function.Injective T := LinearMap.ker_eq_bot.mp
    ((LinearMap.isUnit_iff_ker_eq_bot T).mp hx)
  have hTsurj : Function.Surjective T := LinearMap.range_eq_top.mp
    ((LinearMap.isUnit_iff_range_eq_top T).mp hx)
  constructor
  · apply le_antisymm
    · intro y hy
      have h := (hact y).symm.trans (LinearMap.mem_ker.mp hy)
      have hz : (e.symm y).2 = 0 :=
        hTinj (Subtype.ext (h.trans (congrArg (fun z : P => (z : L)) (map_zero T)).symm))
      rw [← hsplit y, hz]
      simpa only [Submodule.coe_zero, add_zero] using (e.symm y).1.property
    · intro y hy
      exact LinearMap.mem_ker.mpr (ad_eq_zero_on_adjointCentralizer x ⟨y, hy⟩)
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [hact y]
      exact (T (e.symm y).2).property
    · intro y hy
      obtain ⟨z, hz⟩ := hTsurj ⟨y, hy⟩
      exact ⟨(z : L), congrArg (fun v : P => (v : L)) hz⟩

end Langlands.Algebra
