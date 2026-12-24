import Langlands.Endoscopy.Rigid.Global.DiscreteH2
import Langlands.Endoscopy.Rigid.Global.FiniteClasses
import Langlands.Endoscopy.Rigid.Global.SectionSplitting

/-! # Transgression in the global rigid inflation–restriction sequence

The final arrow of (3.18) for abelian coefficients in Kaletha, *Global
rigid inner forms*. It depends only on the finite projections of the
class of the profinite extension.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u w t

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {G : Type w} [CommGroup G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]

local notation "Γ" => Gal(AlgebraicClosure F/F)

section

variable (f : P ι (AlgebraicClosure F) →* G) (hf : IsLocallyConstant f)
  (hσ : ∀ (σ : Gal(AlgebraicClosure F/F)) p, f (σ • p) = σ • f p)

/-- Push a continuous band cocycle into discrete coefficients. -/
def BandCocycle.push (c : BandCocycle ι) : discreteCocycles Γ G :=
  ⟨fun x => f (c.val x), hf.comp_continuous c.property, by simp only [c.val.normalized, map_one],
    fun σ τ υ => by
      have h := congrArg f (c.val.cocycle σ τ υ)
      rw [map_mul, map_mul, hσ] at h
      exact h⟩

/-- Evaluation of a global band class by a locally constant equivariant map. -/
def BandH2.push (ξ : BandH2 ι) : DiscreteH2 Γ G :=
  Quotient.lift (fun c : BandCocycle ι => DiscreteH2.mk (c.push f hf hσ)) (by
    rintro c d ⟨b, hb, h⟩
    apply (DiscreteH2.mk_eq_iff _ _).mpr
    refine ⟨f ∘ b, hf.comp_continuous hb, fun σ τ => ?_⟩
    have e := congrArg f (h σ τ)
    simp only [map_mul, hσ] at e
    exact e) ξ

theorem BandCocycle.push_toClass (c : BandCocycle ι) :
    c.toClass.push f hf hσ = DiscreteH2.mk (c.push f hf hσ) := rfl

theorem BandH2.map_push {H : Type t} [CommGroup H] [MulDistribMulAction Γ H]
    (g : G →* H) (hg : ∀ (σ : Γ) x, g (σ • x) = σ • g x) (ξ : BandH2 ι) :
    DiscreteH2.map (ContinuousMonoidHom.id Γ) g hg (ξ.push f hf hσ) =
      ξ.push (g.comp f) (hf.comp g) (fun σ p => (congrArg g (hσ σ p)).trans (hg σ (f p))) := by
  induction ξ using Quotient.inductionOn with
  | _ c => rfl

/-- Equality at one level suffices for a homomorphism factoring through it. -/
theorem BandH2.push_eq_of_factor {i : Index F} (g : LevelPoints ι i (AlgebraicClosure F) →* G)
    (hg : ∀ (σ : Γ) p, g (σ • p) = σ • g p) (he : f = g.comp (proj ι i _).toMonoidHom)
    {ξ η : BandH2 ι} (h : ξ.finiteImage i = η.finiteImage i) :
    ξ.push f hf hσ = η.push f hf hσ := by
  induction ξ using Quotient.inductionOn with
  | _ c =>
    induction η using Quotient.inductionOn with
    | _ d =>
      change (c.finiteImage i).toClass = (d.finiteImage i).toClass at h
      obtain ⟨b, hb, hk⟩ := Quotient.exact h
      apply (DiscreteH2.mk_eq_iff _ _).mpr
      refine ⟨g ∘ b, ((IsLocallyConstant.iff_continuous _).mpr hb).comp g, fun σ τ => ?_⟩
      have e := congrArg g (hk σ τ)
      simp only [map_mul, hg] at e
      change f (c.val (σ, τ)) * g (b (σ * τ)) = g (b σ) * (σ • g (b τ)) * f (d.val (σ, τ))
      rw [he]
      exact e

end

variable {Z : Subgroup G} (E : PExtension ι)

/-- The abelian transgression, with the sign fixed by the left cocycle law. -/
def transgression (φ : InvariantHom ι Z) : DiscreteH2 Γ G :=
  E.toClass.push φ.val φ.property.1 φ.property.2.2

theorem transgression_eq_of_finiteImages {D : PExtension ι}
    (h : ∀ i, E.toClass.finiteImage i = D.toClass.finiteImage i) (φ : InvariantHom ι Z) :
    transgression E φ = transgression D φ := by
  obtain ⟨i, g, he, _, hg⟩ := φ.factor
  exact BandH2.push_eq_of_factor _ _ _ g hg he (h i)

theorem transgression_eq (a : GlobalSection E) (φ : InvariantHom ι Z) :
    transgression E φ = DiscreteH2.mk (a.factorSet.push φ.val φ.property.1 φ.property.2.2) := by
  rw [transgression, ← a.factorSet_toClass, BandCocycle.push_toClass]

/-- Exactness at the invariant band homomorphisms in the abelian case. -/
theorem mem_range_restriction_iff_transgression (hZ : Z ≤ Subgroup.center G) (φ : InvariantHom ι Z) :
    φ ∈ Set.range (restriction E hZ) ↔ transgression E φ = 1 := by
  let a := GlobalSection.ofExtension E
  rw [a.mem_range_restriction_iff hZ, transgression_eq E a, DiscreteH2.mk_eq_one_iff]
  rfl

end Langlands.Endoscopy.Rigid.Global
