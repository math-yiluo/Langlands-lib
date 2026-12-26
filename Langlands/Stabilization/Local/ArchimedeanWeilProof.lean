import Langlands.Stabilization.Local.ArchimedeanWeilKernel
import Langlands.Stabilization.Local.ArchimedeanRetractionProof

/-! # Lifting archimedean two-term classes through a splitting layer -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanWeil

open NumberField ClassFieldTheory.Global Weil.Archimedean RelativeWeilGroup
open Langlands.Global Langlands.Global.AdelicFunctoriality

universe u v w

variable {c : FundamentalClass.ClassFamily.{u}} {F E : Type u}
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]

private theorem complexCase {ψ : E →+* ℂ} (h : Module.finrank F E = 1)
    (j : ComplexWeil →ₜ* RelativeWeilGroup c F E) (hj : IsComplexLocalRelativeWeilMap ψ j) :
    ∃ f : RelativeWeilGroup c F E →ₜ* ComplexWeil, (∀ b, f (j b) = b) ∧
      ∀ g, projection c F E (j (f g)) = projection c F E g := by
  have trivial : Subsingleton (E ≃ₐ[F] E) := by
    apply (Nat.card_eq_one_iff_unique.mp _).1
    rw [IsGalois.card_aut_eq_finrank, h]
  obtain ⟨hψ, _, ψw, hc, hk⟩ := hj
  have hw : (InfinitePlace.mk ψ).IsComplex := by
    apply InfinitePlace.IsComplex.of_comap (algebraMap F E)
    rw [InfinitePlace.comap_mk, InfinitePlace.isComplex_mk_iff]
    exact hψ
  obtain ⟨R, hR⟩ := ArchimedeanRetraction.retract.1 _ hw
  obtain ⟨r, inv, _⟩ := kernel hw ψw hc.1 j hk R hR
  refine relative j r (fun _ => ⟨1, Subsingleton.elim _ _⟩) (fun _ => Subsingleton.elim _ _)
    inv (fun b a => ?_)
  rw [Subsingleton.elim (projection c F E (j b)) 1,
    show (1 : E ≃ₐ[F] E).toRingEquiv = RingEquiv.refl E from rfl, ideleClassEquiv_refl,
    mul_comm b, mul_inv_cancel_right]
  rfl

open RealWeil in
private theorem components (b : RealWeil) :
    ∃ z : ℂˣ, b = ofComplex z ∨ b = ofComplex z * j := by
  obtain ⟨z, e⟩ := b
  refine ⟨z, ?_⟩
  cases e
  · exact Or.inl rfl
  · right
    change ((z, true) : RealWeil) = (z * 1 * 1, true)
    simp

open RealWeil in
private theorem realCase [Algebra.IsQuadraticExtension F E] {ψ : E →+* ℂ}
    (hψ : ¬ ComplexEmbedding.IsReal ψ) (ι : RealWeil →ₜ* RelativeWeilGroup c F E)
    (hι : IsRealLocalRelativeWeilMap ψ ι) :
    ∃ f : RelativeWeilGroup c F E →ₜ* RealWeil, (∀ b, f (ι b) = b) ∧
      ∀ g, projection c F E (ι (f g)) = projection c F E g := by
  obtain ⟨hr, hp, ψw, hc, hk⟩ := hι
  have hw : (InfinitePlace.mk ψ).IsRamified F :=
    InfinitePlace.isRamified_mk_iff_isMixed.mpr ⟨hr, hψ⟩
  let q := projection c F E
  let σ := q (ι j)
  have hσ : σ ≠ 1 := by
    intro e
    apply hψ
    rw [ComplexEmbedding.isReal_iff]
    ext x
    have hx : ψ (σ x) = toGalois j (ψ x) := hp j x
    rw [e, toGalois_j] at hx
    exact hx.symm
  have hq (z : ℂˣ) : q (ι (ofComplex z)) = 1 := by
    ext x
    apply ψ.injective
    exact hp (ofComplex z) x
  have surj : Function.Surjective (q.comp ι.toMonoidHom) := by
    intro τ
    by_cases e : τ = 1
    · exact ⟨1, (map_one _).trans e.symm⟩
    · refine ⟨j, ?_⟩
      exact ((Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp RealInversion.card_aut).unique hσ e
  obtain ⟨R, hR, eqv⟩ := ArchimedeanRetraction.retract.2 _ hw σ hσ
  obtain ⟨r, inv, act⟩ := kernel hw.isComplex ψw hc.1 (fun z => ι (ofComplex z))
    (fun x => (hk x).2 hψ) R hR
  refine relative ι (ofComplex.comp r) surj (fun _ => hq _) ?_ ?_
  · intro a b ha
    obtain ⟨z, rfl | rfl⟩ := components b
    · exact congrArg ofComplex (inv a z ha)
    · exfalso
      apply hσ
      have he : q (ι (ofComplex z * j)) = 1 := ha ▸ projection_inclusion c F a
      rw [map_mul, map_mul, hq, one_mul] at he
      exact he
  · intro b a
    change b * ofComplex (r a) * b⁻¹ = ofComplex (r (ideleClassEquiv (q (ι b)).toRingEquiv a))
    have comm (z t : ℂˣ) : ofComplex z * ofComplex t * (ofComplex z)⁻¹ = ofComplex t := by
      rw [← map_mul, mul_comm z, map_mul, mul_inv_cancel_right]
    obtain ⟨z, rfl | rfl⟩ := components b
    · rw [hq, show (1 : E ≃ₐ[F] E).toRingEquiv = RingEquiv.refl E from rfl,
        ideleClassEquiv_refl, comm]
      rfl
    · rw [map_mul, map_mul, hq, one_mul, act a _ (eqv a), mul_inv_rev,
        mul_assoc (ofComplex z) j, ← mul_assoc, mul_assoc (ofComplex z) (j * _),
        j_conjugation, comm]

/-- Archimedean localization is split over the prescribed Galois quotient. -/
theorem lift : Statement.{u,v,w} := by
  intro c F _ _ Ω _ _ h S E φ
  constructor
  · intro dim j hj
    obtain ⟨ψ, _, x, hx⟩ := hj E
    exact absolute S E j x (complexCase dim _ hx)
  · intro _ nonreal j hj
    obtain ⟨ψ, he, x, hx⟩ := hj E
    exact absolute S E j x (realCase (nonreal ψ he) _ hx)

end Langlands.Stabilization.Local.ArchimedeanWeil
