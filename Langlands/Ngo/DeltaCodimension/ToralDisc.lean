import Langlands.Ngo.Hitchin.Jet
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.ToralGenerators
import Langlands.Ngo.ToralScalarExtension

/-! # Invariant coordinates on a framed formal disc -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.AlgebraicGeometry.Picard

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

section

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
  {X : Over (Spec (.of k))} {t : Spec (.of K) ⟶ Spec (.of k)}
  (d : FormalDisc X t) (φ : K →+* Ω)

/-- Extension of the disc as a morphism over the original curve. -/
abbrev discMap : Over.mk (Spec.map (CommRingCat.ofHom (PowerSeries.map φ)) ≫ d.toCurve) ⟶
    Over.mk d.toCurve :=
  Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.map φ))) rfl

/-- Restriction of a section to the extended disc as a point over the curve. -/
abbrev discPoint {C : Over X.left} {σ : Spec (.of Ω) ⟶ Spec (.of k)}
    (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ) (p : Parameter X C (Over.mk σ)) :
    Over.mk (Spec.map (CommRingCat.ofHom (PowerSeries.map φ)) ≫ d.toCurve) ⟶ C :=
  Over.homMk (d.extend φ hσ ≫ p.left) (d.extend_parameter φ hσ p)

end

/-- A single chart over the field of the disc computes local arcs in the chosen
invariant generators after every field extension. The underlying split point is
the one obtained by restricting both frames. -/
def ToralDiscStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Over (Spec (.of k))}
    {ι : Type v} [Finite ι] {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
    [Module.Free ℤ M] [Module.Finite ℤ M] {P : RootDatum ι M M'} [Finite P.weylGroup]
    {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
    {D : LineBundle X.left} {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec (.of k)}
    (d : FormalDisc X t) (e : LineFrame D (Over.mk d.toCurve))
    (s : ρ.F.obj (op (Over.mk d.toCurve))) (F : ToralGenerators K P),
    ∃ τ : DiscTrivialization (E.twistedBase D) d (ULift.{u} (Fin (Module.finrank ℤ M))),
      ∀ {Ω : Type u} [Field Ω] (φ : K →+* Ω) {σ : Spec (.of Ω) ⟶ Spec (.of k)}
        (hσ : Spec.map (CommRingCat.ofHom φ) ≫ t = σ)
        (p : Parameter X (E.twistedBase D) (Over.mk σ)),
        letI := φ.toAlgebra
        letI := (Spec.preimage σ).hom.toAlgebra
        ∃ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω,
          (∀ i, localArc φ d hσ τ p (ULift.up i) =
            a (invariantScalarMap K Ω P (F.equiv (MvPolynomial.X i)))) ∧
          Spec.map (CommRingCat.ofHom a.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (invariantScalarMap k Ω P)) =
            (E.baseCoords (e.restrict (discMap d φ)) (ρ.F.map (discMap d φ).op s)
              (discPoint d φ hσ p)).left ≫ pullback.fst _ _

end Langlands.Ngo.DeltaCodimension
