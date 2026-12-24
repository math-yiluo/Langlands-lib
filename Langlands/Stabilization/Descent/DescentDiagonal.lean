import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # Lifting a cochain from geometric adeles modulo the diagonal centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.LocalDuality

universe u

namespace DescentDiagonal

section
variable {Γ B : Type u} [Group Γ] [Group B] [MulDistribMulAction Γ B]

/-- Action on the quotient by an invariant normal subgroup. -/
@[instance_reducible] def quotientAction (N : Subgroup B) [N.Normal]
    (h : ∀ (σ : Γ) b, b ∈ N → σ • b ∈ N) : MulDistribMulAction Γ (B ⧸ N) := by
  let e (σ : Γ) := QuotientGroup.map N N (MulDistribMulAction.toMonoidHom B σ)
    (fun {b} hb => h σ b hb)
  refine { smul := fun σ x => e σ x
           one_smul := ?_
           mul_smul := ?_
           smul_one := fun σ => map_one (e σ)
           smul_mul := fun σ => map_mul (e σ) }
  · intro σ τ x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact congrArg (QuotientGroup.mk' N) (mul_smul σ τ a)
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact congrArg (QuotientGroup.mk' N) (one_smul Γ a)

theorem stable_center (σ : Γ) (b : B) (hb : b ∈ Subgroup.center B) :
    σ • b ∈ Subgroup.center B := by
  apply Subgroup.mem_center_iff.mpr
  intro t
  simpa only [smul_mul', smul_inv_smul] using
    congrArg (fun w => σ • w) (Subgroup.mem_center_iff.mp hb (σ⁻¹ • t))

end

variable {F : Type u} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Geometric points over the direct-limit adelic algebra. -/
abbrev Points := Lie.AffinePoints G (GeomAdeles F)

/-- The diagonal of the centre of the geometric point group. -/
def center : Subgroup (Points G) := (Subgroup.center (Geom G)).map (Adelic.diagonal G)

/-- Galois action through the algebraic closure in the tensor product. -/
scoped instance action : MulDistribMulAction (Gal F) (Points G) where
  smul σ a := Adelic.action G σ a
  one_smul a := DFunLike.congr_fun (map_one (Adelic.action G)) a
  mul_smul σ τ a := DFunLike.congr_fun (map_mul (Adelic.action G) σ τ) a
  smul_one σ := map_one (Adelic.action G σ)
  smul_mul σ := map_mul (Adelic.action G σ)

theorem stable (σ : Gal F) (a : Points G) (ha : a ∈ center G) : σ • a ∈ center G := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨σ • b, stable_center σ b hb, (Adelic.action_diagonal G σ b).symm⟩

/-- The map on coefficients in [46, theorem 2.2] as used in MW VII.7.7. -/
def diagonal [Subgroup.Normal (center G)] :
    Geom G ⧸ Subgroup.center (Geom G) →* Points G ⧸ center G :=
  QuotientGroup.map _ _ (Adelic.diagonal G) (fun {b} hb => ⟨b, hb, rfl⟩)

/-- Surjectivity on locally constant first cohomology modulo the same
geometric centre on both sides. -/
def Surjective [Subgroup.Normal (center G)] : Prop :=
  letI := quotientAction (Subgroup.center (Geom G)) (stable_center (Γ := Gal F))
  letI := quotientAction (center G) (stable G)
  Function.Surjective (mapContinuousH1 (diagonal G) (Γ := Gal F) (by
    intro σ x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (Geom G)) x
    exact congrArg (QuotientGroup.mk' (center G)) (Adelic.action_diagonal G σ b).symm))

end DescentDiagonal

open DescentDiagonal

/-- The construction of the cochain α and the element m on p. 891. -/
def DescentDiagonalStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hc : DescentDiagonal.center G ≤ Subgroup.center (Points G)),
    letI := Subgroup.normal_of_le_center hc
    DescentDiagonal.Surjective G →
    ∀ β : LocallyConstant (Gal F) (Points G),
    (∀ σ τ, σ • β τ * β σ * (β (σ * τ))⁻¹ ∈ DescentDiagonal.center G) →
    ∃ (m : Points G) (α : LocallyConstant (Gal F) (Geom G)),
      (∀ σ, Adelic.diagonal G (α σ) = m * (β σ)⁻¹ * (σ • m)⁻¹) ∧
      ∀ σ τ, α σ * (σ • α τ) * (α (σ * τ))⁻¹ ∈ Subgroup.center (Geom G)

end Langlands.Stabilization.Descent
