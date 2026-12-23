import Langlands.Endoscopy.Weighted.AuxiliaryResidue
import Langlands.Endoscopy.Weighted.AuxiliarySpecialization

/-! # Elliptic generic monodromy from a prescribed split fibre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviQuotientChart
open Nonstandard Ngo

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {D : BasedDatum} {S T : Set D.I} {C : LeviQuotientChart D S P}
  {k : Type*} [Field k] (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [Algebra k Ω]

/-- The generic fibre is nonempty, and one Galois element acts by an
elliptic Weyl twist at every lift in this fibre. -/
def EllipticMonodromy (C : LeviQuotientChart D S P) (b : toralInvariants k P →ₐ[k] Ω) : Prop :=
  (∃ X : ToralPoint D Ω, C.point k X = b) ∧
    ∃ σ : Gal(Ω/F), ∀ X : ToralPoint D Ω, C.point k X = b → X.HasEllipticTwist S σ

theorem EllipticMonodromy.excludes {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra k Ω] {b : toralInvariants k P →ₐ[k] Ω} (h : C.EllipticMonodromy F Ω b)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k))
    {X : ToralPoint D Ω} (hX : C.point k X = b)
    (y : D.Y) (hT : ∀ i ∈ T, D.datum.root' i y = 0)
    (hy : ∃ i ∈ S, D.datum.root' i y ≠ 0) :
    ¬ ∀ σ : Gal(Ω/F), ∃ v ∈ leviWeyl D T, ∀ χ, σ (X χ) = weylPoint v X χ := by
  intro hall
  obtain ⟨σ, hσ⟩ := h.2
  obtain ⟨v, hv, he⟩ := hall σ
  exact (hσ X hX).excludes (by simpa using hW.map (algebraMap k Ω)) y hT hy he hv

variable {R : Type*} [CommRing R] [Algebra k R] [Algebra R F] [Algebra R Ω]
  [IsScalarTower R F Ω] [IsScalarTower k R Ω]
  {b : toralInvariants k P →ₐ[k] R}
  [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]

/-- All Galois conjugates of a lift of a regular invariant point defined
over the base ring belong to its Levi orbit. -/
theorem exists_galois_twist [IsSepClosed Ω]
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (hd : algebraMap R Ω (b (rootDiscriminant k P)) ≠ 0)
    {X : ToralPoint D Ω} (hX : C.point k X = (IsScalarTower.toAlgHom k R Ω).comp b)
    (σ : Gal(Ω/F)) :
    ∃ w ∈ leviWeyl D S, ∀ χ, σ (X χ) = weylPoint w X χ := by
  let s := (σ.toAlgHom.restrictScalars R).restrictScalars k
  have h : s.comp (C.point k X) = (IsScalarTower.toAlgHom k R Ω).comp b := by
    rw [hX]
    exact AlgHom.ext fun f => (σ.toAlgHom.restrictScalars R).commutes (b f)
  have ho := (C.regularFibres_of_unit k hW _ hd).2 X _ hX ((C.point_comp s X).trans h)
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp ho
  exact ⟨w, hw, fun χ => DFunLike.congr_fun he.symm χ⟩

namespace AuxiliaryValue
variable {K L : Type*} [Field K] [Field L] [Finite K] [Algebra k K] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L] [Finite L]
  [IsIntegrallyClosed R] [IsFractionRing R F] [IsGalois F Ω] [IsSepClosed Ω]

set_option maxHeartbeats 700000 in
/-- An invariant section over an integrally closed domain whose residue
is the split auxiliary value has elliptic monodromy over its fraction field. -/
theorem monodromy (a : C.AuxiliaryValue k K L)
    (r : R →ₐ[k] K) (hr : Function.Surjective r)
    (hW : IsUnit (Nat.card D.datum.weylGroup : k)) (hb : r.comp b = a.value) :
    C.EllipticMonodromy F Ω ((IsScalarTower.toAlgHom k R Ω).comp b) := by
  have hΩ : IsUnit (Nat.card D.datum.weylGroup : Ω) := by
    simpa using hW.map (algebraMap k Ω)
  have hd : algebraMap R Ω (b (rootDiscriminant k P)) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R F Ω, map_ne_zero_iff _ (algebraMap F Ω).injective,
      map_ne_zero_iff _ (IsFractionRing.injective R F)]
    intro h
    apply a.discriminant
    rw [← hb, AlgHom.comp_apply, h, map_zero]
  refine ⟨(C.regularFibres_of_unit k hΩ _ hd).1, ?_⟩
  obtain ⟨φ, σ, hφ⟩ := exists_residue_frobenius F Ω r.toRingHom hr
  refine ⟨σ, fun X hX => ?_⟩
  let j := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  obtain ⟨Y, hY, hXY⟩ := specialize hX (j.comp r) φ hφ.1
  have hy : C.point k Y = j.comp a.value := by rw [hY, ← hb]; rfl
  have hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure K) := by
    simpa using hW.map (algebraMap k (AlgebraicClosure K))
  obtain ⟨hreg, w, hw, hell, hf⟩ := a.fibre j hu hy
  obtain ⟨u, hu', hg⟩ := exists_galois_twist F Ω hΩ hd hX σ
  have ht := hXY.twist (f := fun x => x ^ Nat.card K) hφ.2 hg
  have he : w = u := weylPoint_unique hreg hu hw hu'
    (LinearMap.ext fun χ => (hf χ).symm.trans (ht χ))
  exact ⟨hXY.regular hreg, u, hu', he ▸ hell, hg⟩

end AuxiliaryValue
end Langlands.Endoscopy.Weighted.LeviQuotientChart
