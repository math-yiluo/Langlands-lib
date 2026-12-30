import Langlands.Endoscopy.CoTempered.StarProductQuotient
import Langlands.Representation.CompactCoefficient.CentralCharacterQuotient
import Langlands.Representation.Smooth.Factorization.TwoFactorExistenceProof
import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof
import Langlands.Representation.CompactCoefficient.CompactProjectionDistributionConstruction

/-! # Selecting a simple quotient of the isotypic quotient -/

namespace Langlands.Endoscopy.CoTempered
open scoped TensorProduct
open TensorMultiplicity
universe g h r

namespace StarProductQuotient
variable {G : Type g} {H : Type h} [Group G] [Group H]
    {X Y A B : Type r} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- A nonzero map of external tensors identifies their simple first factors. -/
theorem cancel (ρ : Representation ℂ G X) (σ : Representation ℂ G Y)
    (μ : Representation ℂ H A) (τ : Representation ℂ H B)
    [ρ.IsIrreducible] [σ.IsIrreducible]
    (f : (outerTensor ρ μ).IntertwiningMap (outerTensor σ τ)) (hf : f ≠ 0) :
    Nonempty (ρ.Equiv σ) := by
  classical
  obtain ⟨x, a, hxa⟩ : ∃ (x : X) (a : A), f (x ⊗ₜ[ℂ] a) ≠ 0 := by
    by_contra! h
    apply hf
    exact Representation.IntertwiningMap.ext (TensorProduct.ext' h)
  let p : (ρ.tprod (Representation.trivial ℂ G A)).IntertwiningMap
      (σ.tprod (Representation.trivial ℂ G B)) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun g => by
        simpa [outerTensor, Representation.tprod_apply, Representation.trivial]
          using f.isIntertwining' (g, 1) }
  obtain ⟨i, hi⟩ := exists_coefficient_ne_zero σ hxa
  let u := (coefficient σ (Module.Free.chooseBasis ℂ B) i).comp (p.comp (slice ρ a))
  have hu : u ≠ 0 := fun h => hi (congrArg (fun t : ρ.IntertwiningMap σ => t x) h)
  exact ⟨u.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero u).resolve_right hu)⟩

/-- Change the first factor and keep the residual factor literally fixed. -/
noncomputable def congr (ρ : Representation ℂ G X) (σ : Representation ℂ G Y)
    (e : ρ.Equiv σ) (τ : Representation ℂ H B) :
    (outerTensor ρ τ).Equiv (outerTensor σ τ) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ B))
    (fun g => TensorProduct.ext' fun x b => by
      simp [outerTensor, Representation.tprod_apply, e.isIntertwining])

end StarProductQuotient

open StarProductQuotient
open Renard.CompactRepresentation.ProjectionDistribution (compactOpenCofinal)

theorem starProductQuotient : StarProductQuotientStatement.{g,h,r} := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ W ρ hfin hW hρ hi hp
  have hirr : ρ.representation.IsIrreducible := hi
  have hs : IsSmooth (restrictLeft W.representation) := TwoFactorExistence.isSmooth_first hW.1
  have hT : Nontrivial (BigThetaSpace W.representation ρ.representation) := by
    apply (nontrivial_bigThetaSpace_iff hs hρ compactOpenCofinal).mpr
    obtain ⟨p, hp⟩ := hp
    obtain ⟨x, hx⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hi
    obtain ⟨y, rfl⟩ := hp x
    exact ⟨p, fun h => hx (by rw [h]; rfl)⟩
  let Φ := isotypicQuotientMap W.representation ρ.representation compactOpenCofinal hρ hs
  have hΦ : Function.Surjective Φ := isotypicQuotientMap_surjective compactOpenCofinal hρ hs hirr
  have hQ := Unramified.SphericalExistence.isAdmissible_of_surjective compactOpenCofinal Φ hΦ hW
  let Q := SmoothRep.of _ hQ.1
  have hlen : Q.HasFiniteLength := CentralCharacterQuotient.hasFiniteLength_of_surjective
    hfin (SmoothRep.ofHom Φ) hΦ
  have : Nontrivial Q := by
    obtain ⟨x, hx⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hi
    obtain ⟨a, ha⟩ := exists_ne (0 : BigThetaSpace W.representation ρ.representation)
    exact ⟨⟨x ⊗ₜ[ℂ] a, 0, tmul_ne_zero hx ha⟩⟩
  obtain ⟨Z, hZ, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hlen
  have hadm := Unramified.SphericalExistence.isAdmissible_of_surjective compactOpenCofinal
    (SmoothRep.hom q) hq hQ
  obtain ⟨Y, B, σ, τ, _, hσ, hτ, hτi, ⟨e⟩⟩ :=
    admissibleProductFactorization G H _ Z.representation hadm hZ
  let f := e.toIntertwiningMap.comp (SmoothRep.hom q)
  have hf : f ≠ 0 := by
    obtain ⟨z, hz⟩ := CentralCharacterQuotient.exists_ne_zero_of_isIrreducible hZ
    obtain ⟨y, rfl⟩ := hq z
    intro he
    apply hz
    apply e.injective
    exact (congrArg (fun t : Q.representation.IntertwiningMap (outerTensor σ τ) => t y)
      he).trans e.toLinearEquiv.map_zero.symm
  obtain ⟨d⟩ := cancel ρ.representation σ (bigTheta W.representation ρ.representation) τ f hf
  let E := e.trans (StarProductQuotient.congr σ ρ.representation d.symm τ)
  exact ⟨SmoothRep.of τ hτ.1, hτ, hτi, E.toIntertwiningMap.comp ((SmoothRep.hom q).comp Φ),
    E.surjective.comp (hq.comp hΦ)⟩

end Langlands.Endoscopy.CoTempered
