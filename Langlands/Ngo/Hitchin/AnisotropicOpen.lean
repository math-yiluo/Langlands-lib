import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.Ngo.Hitchin.ComponentSheaves
import Langlands.Ngo.Hitchin.RigidifiedComponents

/-!
# The anisotropic open of the regular Hitchin base

Ngô §6.1, first assertion. The pointwise criterion uses the component set
of torsors on the geometric curve. The neutral model and its stalk
comparison intervene in checking openness via the pointed spaces.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Topology

universe u v

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {D : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (c : Parameter X C D)

/-- The components of torsors on the curve at the indicated field-valued point. -/
abbrev componentsAt {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ D.left) :=
  picardComponents (testCurve X D (Over.mk s)) (testCentralizer X J c (Over.mk s))

/-- The geometric criterion for an open of the parameter scheme. -/
def IsAnisotropicOpen (U : D.left.Opens) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ D.left),
    s (IsLocalRing.closedPoint K) ∈ U ↔
      Anisotropic (testCurve X D (Over.mk s)) (testCentralizer X J c (Over.mk s))

/-- Comparison of the neutral quotient on a pointed space with the actual
components over the original parameter, allowing a change of ground field. -/
def NeutralStalkComparison {Y : Scheme.{u}} (f : Y ⟶ D.left) {G : Type v} [Group G]
    {M : Type u} [AddCommGroup M] (ρ : Representation ℤ G M)
    (p : Y → Subgroup G × Subgroup G) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ Y),
    Nonempty ((↑((Scheme.pointSmallEtale z).sheafFiber.obj (neutralComponentSheaf ρ p) :
      AddCommGrpCat.{u}) : Type u) ≃ componentsAt X J c (z ≫ f))

/-- If the full and neutral component groups are finite simultaneously,
the neutral stalk description on all pointed covers cuts out the unique
anisotropic open. Its pointed restrictions have precisely the indices
where the integral monodromy invariants vanish. -/
def AnisotropicOpenStatement : Prop :=
  ∀ (B₀ : Scheme.{u}) (X₀ : Over B₀) [Smooth X₀.hom] (A₀ : Over B₀) (C₀ : Over X₀.left)
    (rs₀ : C₀.left.Opens) (a₀ : Parameter X₀ C₀ A₀) (J₀ J₀' : CommGroupScheme C₀.left),
    let D := regularBase X₀ rs₀ a₀
    let c := regularParameter X₀ rs₀ a₀
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ D.left),
      Anisotropic (testCurve X₀ D (Over.mk s)) (testCentralizer X₀ J₀ c (Over.mk s)) ↔
        Finite (componentsAt X₀ J₀' c s)) →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
      [Smooth X.hom] (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom]
      (T C : Over X.left) (π : T ⟶ C) [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C A)
      (r : (regularBase X rs a).left ⟶ D.left) [IsIntegralHom r] [Surjective r]
      (G : Type v) [Group G] [Finite G] (M : Type u) [AddCommGroup M]
      [Module.Free ℤ M] [Module.Finite ℤ M] (ρ : Representation ℤ G M),
    let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
    let P := fun x : Mark => (pointedBase X rs a π (fixedMark X x A)).left
    let p := fun x : Mark => forgetToRegular X rs a π (fixedMark X x A)
    letI := latticeAction ρ
    ∀ (S : ∀ x : Mark, FrontierStratification (P x))
      (F : ∀ x : Mark, (S x).Index → Subgroup G × Subgroup G),
      (∀ x : Mark, Monotone (F x)) →
      (∀ x : Mark, NeutralStalkComparison X₀ J₀' c (p x ≫ r) ρ (F x ∘ (S x).label)) →
      (∃! U : D.left.Opens, IsAnisotropicOpen X₀ J₀ c U) ∧
      ∀ U : D.left.Opens, IsAnisotropicOpen X₀ J₀ c U →
        ∀ x : Mark, RestrictsToIndices (S x) {i | VanishingInvariants M (F x i)}
          (pointedAnisotropicOpen X rs a π (fixedMark X x A) (r ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin
