import Langlands.Endoscopy.Rigid.GerbeUniqueness
import Langlands.Endoscopy.Rigid.GerbeInputs
import Langlands.GaloisCohomology.Local.Dimension
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Endoscopy.Rigid.LevelSecondCohomology

/-! # Uniqueness of the canonical extension of `Γ` by `u`

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2: two
extensions of `Γ` by `u` with the canonical class are isomorphic. The proof reduces to the
finite levels by `exists_mulEquiv_of_isCanonical`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- For a local field `F` of characteristic `0`, the locally constant crossed homomorphisms
`Γ → u_{E/F,n}(K)` are finitely many: in the nonarchimedean case `H¹(Γ, u_{E/F,n})` is finite,
and in the archimedean case `Γ` is finite. -/
theorem finite_crossedHom_levelU [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (harch : (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) → Finite (K ≃ₐ[F] K)) (i : Level F K) :
    Finite {z : (K ≃ₐ[F] K) → LevelU i //
      IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ * σ • z τ} := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    have hcard : ((Nat.card (levelRep i) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have : Finite (cohomology (levelRep i) 1) := Local.finite_cohomology F K (levelRep i) hcard 1
    have hA := finite_crossedHom_of_finite_cohomology (levelRep i)
    refine Finite.of_injective
      (β := {f : (K ≃ₐ[F] K) → levelRep i //
        IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + (levelRep i).ρ g (f h)})
      (fun z => ⟨fun σ => Additive.ofMul (z.1 σ), z.2.1.comp _, fun g h => ?_⟩) ?_
    · change Additive.ofMul (z.1 (g * h)) =
        Additive.ofMul (z.1 g) + (levelRep i).ρ g (Additive.ofMul (z.1 h))
      rw [z.2.2 g h]
      rfl
    · intro z z' hzz
      exact Subtype.ext (funext fun σ =>
        congrArg Additive.toMul (congrFun (congrArg Subtype.val hzz) σ))
  | archimedean hF =>
    have := harch hF
    exact Subtype.finite

/-- `LevelSecondCohomologyStatement` implies `CanonicalExtensionUniquenessStatement`, given that
`Γ` is finite for archimedean `F` and that local invariants are additive. -/
theorem canonicalExtensionUniqueness_of (hL : LevelSecondCohomologyStatement.{u})
    (hfinΓ : ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K],
      (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) → Finite (K ≃ₐ[F] K))
    (hadd : ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
      ∀ x y, inv (x + y) = inv x + inv y) :
    CanonicalExtensionUniquenessStatement.{u} := by
  intro F K _ _ _ _ inv hinv W W' hW hW'
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := hinv.charZero_sepClosure
  have hsub : ∀ x y, inv (x - y) = inv x - inv y := fun x y =>
    eq_sub_of_add_eq (by rw [← hadd F K inv hinv, sub_add_cancel])
  exact exists_mulEquiv_of_isCanonical inv (finite_crossedHom_levelU hinv (hfinΓ F K))
    (fun i c hc h => ((hL F K inv hinv i).1 c hc).2 h)
    (fun f f' q hf hf' => by simpa only [sub_self] using HasInvariant.mul_inv hsub hf hf')
    W W' hW hW'

/-- `LevelSecondCohomologyStatement` implies `CanonicalExtensionUniquenessStatement`: the
archimedean finiteness of `Γ` is `ArchimedeanGalois.finite_of_archimedean` and the additivity of
local invariants is `IsLocalInvariant.map_add`. -/
theorem canonicalExtensionUniqueness_of_levelSecondCohomology
    (hL : LevelSecondCohomologyStatement.{u}) : CanonicalExtensionUniquenessStatement.{u} :=
  canonicalExtensionUniqueness_of hL
    (fun _ _ _ _ _ _ hF => ArchimedeanGalois.finite_of_archimedean hF)
    (fun _ _ _ _ _ _ _ hinv => hinv.map_add)

/-- Two extensions of `Γ` by `u` with the canonical class are isomorphic (Kaletha 2016, §3.2). -/
theorem canonicalExtensionUniqueness : CanonicalExtensionUniquenessStatement.{u} :=
  canonicalExtensionUniqueness_of_levelSecondCohomology levelSecondCohomology

end Langlands.Endoscopy.Rigid
