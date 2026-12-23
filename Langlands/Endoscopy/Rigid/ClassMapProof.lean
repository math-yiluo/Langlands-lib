import Langlands.Endoscopy.Rigid.ClassMap.Surjective
import Langlands.Endoscopy.Rigid.LevelSecondCohomology

/-! # Kaletha, Proposition 3.2: `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` is bijective

`classMapStatement` proves `ClassMapStatement`: surjectivity is `classMap_surjective`, whose
coboundary criterion is supplied by local Tate duality (nonarchimedean case) and by the explicit
computation over `ℝ` and `ℂ` (archimedean case); injectivity is `classMap_injective`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- **Coboundary criterion** over a local field: a `2`-cocycle with values in a finite smooth
Galois module `A` is a coboundary once its push-forward along every Galois-equivariant
character `A → Kˣ` has invariant `0`. -/
theorem isTwoCoboundary_of_forall_hasInvariant {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv)
    {A : Type u} [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hA : ∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a)
    {d : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A} (hd : IsTwoCocycle d)
    (h : ∀ χ : A →* Kˣ, (∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = Units.map (σ : K →* K) (χ a)) →
      HasInvariant inv (fun σ τ => χ (d σ τ)) 0) :
    IsTwoCoboundary d := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let := v
    let := t
    have := hF
    have := h0
    have : IsSmoothRep (mulRep (G := K ≃ₐ[F] K) A) := isSmoothRep_mulRep_of_isLocallyConstant hA
    exact (isTwoCoboundary_iff_forall_hasInvariant hd).2 h
  | archimedean hF =>
    exact (isTwoCoboundary_iff_forall_hasInvariant_of_archimedean hF
      (IsLocalInvariant.archimedean hF) hd).2 h

/-- **Kaletha, Proposition 3.2.** -/
theorem classMapStatement : ClassMapStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW s ξ hs hps hξ A _ _ _ hA
  exact ⟨fun c hc => classMap_surjective hinv W hW hs hps hξ hA
      (fun d hd h => isTwoCoboundary_of_forall_hasInvariant hinv hA hd h) c hc,
    fun hχ _ hφ heq hcb => classMap_injective hinv W hW hs hps hξ hχ hφ heq hcb⟩

end Langlands.Endoscopy.Rigid
