import Langlands.Endoscopy.Rigid.TorusTateNakayama.Explicit
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof

/-! # The Tate–Nakayama isomorphism of a torus over a nonarchimedean local field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Representation Multiplicative LocalDuality

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Every torus has a local class map `H¹(F, T) ≃ (X_*(T)_Γ)_tor`. -/
theorem exists_isTorusClassMap (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) :
    ∃ d : TorusH1 F K T ≃* TorusClasses F K T, IsTorusClassMap F K T d :=
  (torusDuality F K T hT).1.2.2.1.exists

open GaloisCohomology GaloisCohomology.Local ClassFieldTheory.Local ProfiniteCohomology in
/-- The inverse of the local class map sends the class of a cocharacter `λ` to the class of the
Tate–Nakayama cochain `c ∪ λ`, for every level whose subgroup fixes `X_*(T)` and every
fundamental cocycle `c` of its field. -/
theorem IsTorusClassMap.tateNakayama {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) {d : TorusH1 F K T ≃* TorusClasses F K T}
    (hd : IsTorusClassMap F K T d) (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle (invariant F K) i c)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K T, torusAction F K T σ m = m)
    (ξ : TorsionCoinvariants (torusAction F K T)) (lam : Ylat F K T)
    (hlam : Coinvariants.mk (torusAction F K T) lam = ξ.val) :
    ∃ (zc : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant zc.val),
      zc.val = tateNakayamaCochain i c lam ∧ d.symm (ofAdd ξ) = lcClass zc hz := by
  obtain ⟨d', hd', hform⟩ := i.exists_torusClassMap c hc T hT hY
  obtain rfl : d = d' := (torusDuality F K T hT).1.2.2.1.unique hd hd'
  exact hform ξ lam hlam

/-- The inverses of the local class maps are natural: for `f : T → U`, the class of `λ` is sent
by `f_*` on `H¹` to the class of `f ∘ λ`. -/
theorem IsTorusClassMap.natural {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U)
    {dT : TorusH1 F K T ≃* TorusClasses F K T} {dU : TorusH1 F K U ≃* TorusClasses F K U}
    (hdT : IsTorusClassMap F K T dT) (hdU : IsTorusClassMap F K U dU)
    (ξ : TorsionCoinvariants (torusAction F K T)) (ξU : TorsionCoinvariants (torusAction F K U))
    (lam : Ylat F K T) (h1 : Coinvariants.mk (torusAction F K T) lam = ξ.val)
    (h2 : Coinvariants.mk (torusAction F K U) (latticeMap f lam) = ξU.val) :
    torusH1Map F K f (dT.symm (ofAdd ξ)) = dU.symm (ofAdd ξU) := by
  rw [MulEquiv.eq_symm_apply]
  obtain ⟨⟨hfinU, -, -, eU, heU, -⟩, -⟩ := torusDuality F K U hU
  obtain ⟨p, hp, -⟩ := (torusDuality F K T hT).2 U hU f
  have : Finite (TorusClasses F K U) := Finite.of_equiv _ dU.toEquiv
  apply eq_of_forall_character_eq
  intro χ
  obtain ⟨κU, rfl⟩ := torsionRestriction_surjective_of_duality F K U dU hdU eU heU χ
  obtain ⟨κ, hpull, -⟩ := hp.1 κU
  have hv := (hdT κ (dT.symm (ofAdd ξ)) _).mp rfl
  have hw := (hdU κU (torusH1Map F K f (dT.symm (ofAdd ξ))) _).mp rfl
  rw [← torusCupDescent F K T U hT hU f κ κU hpull _ _ _ hv hw, MulEquiv.apply_symm_apply]
  change onCoinvariants _ κ (ofAdd ξ.val) = onCoinvariants _ κU (ofAdd ξU.val)
  rw [← h1, ← h2]
  exact hpull lam

end Langlands.Endoscopy.Rigid
