import Langlands.Stabilization.Descent.DescentDiagonal
import Langlands.Stabilization.Descent.DescentHasse
import Langlands.Stabilization.TwistedElliptic.GeometricCharacter

/-! # The comparison cocycle and the first component in the reverse inclusion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.LocalDuality Endoscopy.StableOrbit
  Endoscopy.TwistedConjugacy DescentDiagonal DescentInclusion

open scoped TwistedElliptic.Adelic

universe u v

namespace DescentFirst

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The torus coefficients of the adelic cocycle. -/
abbrev TorusPoints := Adelic.Points T (GeomAdeles F)

/-- Pass to the relative class. -/
def project : LocallyConstantH1 (Gal F) (TorusPoints T) → Adelic.First T :=
  mapContinuousH1 (Adelic.proj T) (fun _ _ => rfl)

variable {T}

/-- Localization of the transported torus and its inclusion in the local cover. -/
structure Place (e : TorusPoints T →* Points G) extends DescentComponent (Gal F) (Points G) where
  U : Type u
  [groupU : CommGroup U]
  [actU : MulDistribMulAction Δ U]
  loc : TorusPoints T →* U
  equivT : ∀ σ b, loc (ρ σ • b) = σ • loc b
  j : U →* H
  inj : Function.Injective j
  equivJ : ∀ (σ : Δ) b, j (σ • b) = σ • j b
  square : ∀ b, j (loc b) = ev (e b)

attribute [instance] Place.groupU Place.actU

namespace Place
variable {e : TorusPoints T →* Points G} (P : Place e)

/-- Localization on the torus cohomology set. -/
def restrict (a : LocallyConstantH1 (Gal F) (TorusPoints T)) : H1 P.Δ P.U :=
  (restrictClass P.ρ P.cont P.loc P.equivT a).val

/-- The local representative is obtained by the central connecting map
using the lift with torus correction ξ. -/
def Represents (x : Points G) (a : LocallyConstantH1 (Gal F) (TorusPoints T)) : Prop :=
  ∃ (ξ : P.U) (c : Cocycle P.Δ P.U), IsLocallyConstant c.val ∧
    P.restrict a = Quotient.mk _ c ∧ ∀ σ,
      P.j (c.val σ) = boundary P.Δ (P.ev x * P.j ξ) σ ∧ P.j (c.val σ) ∈ Subgroup.center P.H

end Place
end DescentFirst

open DescentFirst

/-- Equation (15) and the first component of the image comparison in VII.7.7. -/
def DescentFirstStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I H : Type u) [Group I] [Group H]
    [MulDistribMulAction (Gal F) I] [MulDistribMulAction (Gal F) H]
    (D : DescentInclusion (Gal F) I H) (π : Geom G →* I) (e : TorusPoints T →* Points G)
    (m : Points G) (α : LocallyConstant (Gal F) (Geom G)) (β : LocallyConstant (Gal F) (TorusPoints T))
    (Y : H) (j : Geom G) (ζ : I) (g : fixedGroup (Gal F) H),
    (∀ (σ : Gal F) a, π (σ • a) = σ • π a) → (Subgroup.center I).comap π ≤ Subgroup.center (Geom G) →
    Function.Injective e → (∀ (σ : Gal F) a, e (σ • a) = σ • e a) →
    DescentDiagonal.center G ≤ Subgroup.center (Points G) →
    DescentDiagonal.center G ≤ (Adelic.diagonal T.toGrp).range.map e →
    (∀ σ, Adelic.diagonal G (α σ) = m * (e (β σ))⁻¹ * (σ • m)⁻¹) →
    (∀ σ, ∃ z ∈ Subgroup.center I, boundary (Gal F) Y σ = D.j (π (α σ) * z)) →
    ζ ∈ Subgroup.center I →
    (∀ σ, boundary (Gal F) (D.j (π j * ζ) * Y * g.val) σ ∈ (Subgroup.center I).map D.j) →
    let x := Adelic.diagonal G j * m
    ∃ ψ : Cocycle (Gal F) (TorusPoints T), IsLocallyConstant ψ.val ∧
      (∀ σ, e (ψ.val σ) = x⁻¹ * (σ • x) ∧
        e (ψ.val σ) * e (β σ) ∈ DescentDiagonal.center G) ∧
      ∃ b : Cocycle (Gal F) (Adelic.Classes T), (∀ σ, b.val σ = Adelic.proj T (β σ)) ∧
      ∃ hb : IsLocallyConstant b.val,
        ∀ (V : Type v) (P : V → Place e),
        Function.Injective (fun a v => (P v).restrict a) →
        ∀ a, (∀ v, (P v).Represents x a) → project T a = lcClass b hb

end Langlands.Stabilization.Descent
