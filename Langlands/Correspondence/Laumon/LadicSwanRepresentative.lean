import Langlands.Correspondence.HenniartLadicWeilTransportProof
import Langlands.Correspondence.Laumon.IrreducibleSwanFromLastBreak

/-!
# The transported Swan exponent on a representative

For an irreducible ℓ-adic Galois class `ρ` of a nonarchimedean local field, with `ℓ` different
from the residue characteristic, `ladicHasSwan_iff_ladicSwan_eq` shows that the Swan predicate
`LadicHasSwan K Ω ℓ ι ρ s` holds exactly when Laumon's slope-weighted Swan sum `ladicSwan` of a
given representative of `ρ` equals `s`. `ladicGaloisLastBreak_twist` shows that a twist by a
character trivial on inertia does not change the Galois last upper break.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open FiniteRepresentation LocalNumerical Weil.Local.SepClosed
open Ramification.Local VirtualRepresentation.LocalWeil.SepClosed.Ramification
open scoped ValuativeRel

universe uG uK uΩ uW

section Continuity

variable {G : Type uG} [Group G] [TopologicalSpace G] (ℓ : ℕ) [Fact ℓ.Prime]

/-- ℓ-adic continuity is invariant under isomorphism of finite-dimensional representations. -/
theorem isLadicContinuous_of_equiv
    {A B : FiniteRepresentation.{0, uG, uW} (PadicAlgCl ℓ) G} (e : FiniteRepresentation.Equiv A B)
    (hc : IsLadicContinuous ℓ A) : IsLadicContinuous ℓ B := by
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) A) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A)
  let : TopologicalSpace (Module.End (PadicAlgCl ℓ) B) :=
    moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) B)
  let : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) A) := ⟨rfl⟩
  let : IsModuleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) B) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) B)
  exact ((IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.conj.toLinearMap).comp hc).congr
    fun g => e.conj_apply_self g

end Continuity

variable (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω
local notation "π" =>
  (@localProjection K _ _ _ _ Ω _ _ _ (IsSepClosure.sep_closed K))

/-- Every representative of an irreducible ℓ-adic class of rank `k + 1` is ℓ-adically
continuous, irreducible and of rank `k + 1`. -/
theorem ladicRepresentative_properties {k : ℕ}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ k.succPNat)
    {A : FiniteRepresentation.{0, uΩ, uW} E Γ}
    (hA : classOf A = ladicClassForget K Ω ℓ ρ) :
    IsLadicContinuous ℓ A ∧ A.representation.IsIrreducible ∧ A.rank = k + 1 := by
  obtain ⟨B, hB⟩ := Quotient.exists_rep ρ.val
  have hB' : classOf B.val = ladicClassForget K Ω ℓ ρ :=
    congrArg (forgetPropertyClass _) hB
  obtain ⟨e⟩ := (classOf_eq_iff B.val A).mp (hB'.trans hA.symm)
  have hBi := B.property.2.2
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hBi ⊢
  exact ⟨isLadicContinuous_of_equiv ℓ e B.property.1,
    (Representation.IntertwiningMap.equivLinearMapAsModule B.val.representation
      A.representation e.toIntertwiningMap).isSimpleModule_iff_of_bijective e.bijective |>.mp hBi,
    (congrArg classRank hA).trans ρ.property⟩

/-- For `ℓ` different from the residue characteristic and every embedding `ι : E →+* ℂ`, an
irreducible ℓ-adic class `ρ` has Swan exponent `s` in the sense of `LadicHasSwan` exactly when
Laumon's slope-weighted Swan sum of a given representative `A` of `ρ` is `s`. Both sides equal
the rank times the Galois last upper break of `A`. -/
theorem ladicHasSwan_iff_ladicSwan_eq (hℓ : (ℓ : 𝓀[K]) ≠ 0) (ι : E →+* ℂ) {k s : ℕ}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ k.succPNat)
    {A : FiniteRepresentation.{0, uΩ, uW} E Γ}
    (hA : classOf A = ladicClassForget K Ω ℓ ρ) :
    LadicHasSwan K Ω ℓ ι ρ s ↔ ladicSwan (MonoidHom.id Γ) A = s := by
  obtain ⟨hc, hi, hrank⟩ := ladicRepresentative_properties K Ω ℓ ρ hA
  obtain ⟨σ, hσ⟩ := ladicWeilTransport K Ω ℓ hℓ ι k ρ
  obtain ⟨C, hC⟩ := Quotient.exists_rep σ.val
  let B := ladicScalarExtension ℓ ι (restrict (π).toMonoidHom A)
  have hB : classOf B = weilClassForget K Ω σ := by
    change LocalNumerical.ladicWeilTransport K Ω ℓ ι (classOf A) = _
    rw [hA, hσ]
  have hC' : classOf C.val = weilClassForget K Ω σ :=
    congrArg (forgetPropertyClass _) hC
  obtain ⟨e⟩ := (classOf_eq_iff B C.val).mp (hB.trans hC'.symm)
  have hSwan := ladicSwan_eq_rank_mul_galoisLastBreak K Ω ℓ A hc hi ι
    ((isContinuous_iff_of_equiv e).mpr C.property.1)
    ((Weil.IsomorphismInvariance.irreducible_iff e).mpr C.property.2)
  rw [hrank] at hSwan
  rw [hSwan]
  exact (ladicHasSwan_iff_ladicGaloisLastBreak K Ω ℓ ladicWeilTransport hℓ ι ρ hA).trans eq_comm

/-- Twisting by a character of the Galois group that is trivial on absolute inertia does not
change the Galois last upper break: the nonnegative upper ramification groups lie in inertia,
where the twisted and the original actions agree. -/
theorem ladicGaloisLastBreak_twist (χ : Γ →* Eˣ)
    (hχ : ∀ i : LocalGalois.SepClosed.absoluteInertia K Ω, χ i = 1)
    (A : FiniteRepresentation.{0, uΩ, uW} E Γ) :
    ladicGaloisLastBreak K Ω ℓ (FiniteRepresentation.twist χ A) =
      ladicGaloisLastBreak K Ω ℓ A := by
  apply congrArg sInf
  ext r
  refine and_congr_right fun hr => forall_congr' fun g => imp_congr_right fun hg => ?_
  have hinertia : g ∈ LocalGalois.SepClosed.absoluteInertia K Ω :=
    (localAbsoluteUpperRamificationGroup_antitone K Ω hr).trans
      (le_of_eq (absoluteUpperInertia K Ω)) hg
  have hχg : χ g = 1 := hχ ⟨g, hinertia⟩
  change ((χ g : Eˣ) : E) • (A.representation g) = 1 ↔ A.representation g = 1
  rw [hχg, Units.val_one, one_smul]

end Langlands.Henniart.Laumon
