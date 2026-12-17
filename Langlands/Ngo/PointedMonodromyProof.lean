import Langlands.Ngo.PointedTranslation
import Langlands.Ngo.PointedOrbitProof

/-! # Galois translation on the regular geometric fibre -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

section FieldPoint

variable {S : Scheme.{u}} {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
  (r : Spec (CommRingCat.of F) ⟶ S)

/-- Each geometric automorphism fixes the projection to the original field point. -/
theorem geometricGalois_projection (σ : Ω ≃ₐ[F] Ω) :
    geometricGalois r σ ≫ geometricProjection r Ω = geometricProjection r Ω :=
  Over.OverMorphism.ext (galoisBaseMap_over F Ω σ)

/-- Restriction by these morphisms acts on points on the left. -/
theorem geometricGalois_mul (σ τ : Ω ≃ₐ[F] Ω) :
    geometricGalois r (σ * τ) = geometricGalois r σ ≫ geometricGalois r τ :=
  Over.OverMorphism.ext (galoisBaseMap_mul F Ω σ τ)

end FieldPoint

attribute [local instance] finite_weylGroup

/-- The unique translations to the Galois conjugates of a pointing form a homomorphism. -/
theorem pointedMonodromy {k : Type u} [Field k] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] {P : RootDatum I X Y} [P.IsReduced] (b : P.Base)
    {D : Type v} [Group D] {S : Scheme.{u}} {ρ : EtaleRightTorsor S D}
    {f : S ⟶ Spec (CommRingCat.of k)} {a : D →* P.Aut} {A : ToralTwist f ρ a} (W : A.Weyl)
    {F : Type u} [Field F] (r : Spec (CommRingCat.of F) ⟶ S) (c : Over.mk r ⟶ A.base.bundle)
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsSepClosed Ω] :
    PointedMonodromyStatement b W r c Ω := by
  intro hgood hreg s x hx
  have hreg' : (geometricProjection r Ω ≫ c).left ⁻¹ᵁ A.regular = ⊤ := by
    rw [Over.comp_left, Scheme.Hom.comp_preimage, hreg, Scheme.Hom.preimage_top]
  have hweyl := (pointedOrbit b W (algebraBaseMap F Ω ≫ r)
    (geometricProjection r Ω ≫ c) hgood hreg').2.2
  let t : A.Pointing (geometricTest r Ω) := ⟨s, x⟩
  have htrans (σ : Ω ≃ₐ[F] Ω) : ∃! q, W.translate t q = t.restrict (geometricGalois r σ) := by
    let : Nonempty (geometricTest r Ω).left := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
    let : Subsingleton (geometricTest r Ω).left := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
    apply W.existsUnique_translate
    apply hweyl s x (geometricGalois r σ ≫ x) hx
    rw [Category.assoc, hx, ← Category.assoc, geometricGalois_projection]
  choose q hq using fun σ => (htrans σ).exists
  have hmul (σ τ : Ω ≃ₐ[F] Ω) : q (σ * τ) = q σ * q τ := by
    apply (htrans (σ * τ)).unique (hq _)
    rw [W.translate_mul, hq σ, ← W.restrict_translate, hq τ, geometricGalois_mul]
    apply ToralTwist.Pointing.ext
    · simp only [ToralTwist.Pointing.restrict, op_comp, Functor.map_comp, types_comp_apply]
    · exact (Category.assoc _ _ _).symm
  let π := MonoidHom.mk' q hmul
  refine ⟨π, (W.isPointedMonodromy_iff t π).2 (fun σ => (hq σ).symm), ?_⟩
  intro π' hπ'
  apply MonoidHom.ext
  intro σ
  exact (htrans σ).unique ((W.isPointedMonodromy_iff t π').1 hπ' σ).symm (hq σ)

end Langlands.Ngo
