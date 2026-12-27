import Langlands.Endoscopy.GeometricTransfer.KRealCoordinates
import Langlands.Endoscopy.GeometricTransfer.KRealSigns
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Anti-invariant characters on the full twisted centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer LocalDuality RealPhase

/-- Detection by a family closed under multiplication gives every character of
a finite abelian group. -/
theorem surjective_of_detect {A H : Type*} [CommGroup A] [CommGroup H]
    [Finite H] (g : A →* H →* ℂˣ) (h : ∀ y : H, y ≠ 1 → ∃ x, g x y = -1) :
    Function.Surjective g := by
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom H ℂ
  have hi : (e (e.symm (OrderDual.toDual g.range))).ofDual = g.range := by
    rw [OrderIso.apply_symm_apply]; rfl
  intro ψ
  change ψ ∈ g.range
  rw [← hi, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
  intro y hy
  by_cases he : y = 1
  · rw [he, map_one]
  obtain ⟨x, hx⟩ := h y he
  have ht : g x y = 1 :=
    (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ g.range y).mp hy (g x) ⟨x, rfl⟩
  have bad : (-1 : ℂ) = 1 := congrArg Units.val (hx.symm.trans ht)
  norm_num at bad

namespace KFrame
variable {K : MW.KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)
  (hθ : FiniteGeometricOuterOrder (K.θ p.1))
local notation "L" => AlgebraicClosure ℝ
local notation "H" => (classSubgroup m hθ)

include hθ in
theorem full_multiplicative : IsMultiplicativeType m.full.toGrp := by
  have hG := (K.family.component p.1).reductive
  obtain ⟨E⟩ := m.exists_enclosingTorus hG hθ
  apply E.maximal.1.isMultiplicativeType.of_isClosedSubgroup (CommGroupScheme.groupHom E.j)
  apply IsClosedSubgroup.of_comp E.maximal.2.1
  rw [E.fac]
  have : IsAffineHom (K.family.component p.1).G.X.hom := hG.isAffineHom
  obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable
    (adjointAt (K.θ p.1) p.2).hom
  rw [← m.represents.isoOfIsRepresentedBy_hom_comp hi]
  exact (IsClosedSubgroup.of_iso (m.represents.isoOfIsRepresentedBy hi)).comp hc

local instance : LocallyOfFiniteType m.full.X.hom := inferInstanceAs (LocallyOfFiniteType m.Z.X.hom)
local instance : IsAffineHom m.full.X.hom := m.affine

/-- Character coordinates using the entire centralizer, including its components. -/
abbrev fullCoordinates := realCoordinates m.full (full_multiplicative m hθ)

local notation "D" => (fullCoordinates m hθ)

def classSign : (D).anti →* H →* ℂˣ :=
  MonoidHom.mk' (fun x => ((D).character x).comp (H).subtype) (by
    intro x y; rw [map_mul]; rfl)

theorem classSign_detect (y : H) (hy : y ≠ 1) : ∃ x, classSign m hθ x y = -1 :=
  real_detect m.full (full_multiplicative m hθ) y.val (fun he => hy (Subtype.ext he))

theorem classSign_surjective : Function.Surjective (classSign m hθ) := by
  have := finite_classSubgroup m hθ
  exact surjective_of_detect (classSign m hθ) (classSign_detect m hθ)

/-- The finite quotient seen on the rational classes of the orbit. -/
def classSignQuotient : ((D).anti ⧸ (classSign m hθ).ker) ≃* (H →* ℂˣ) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (classSign_surjective m hθ)

theorem classSignQuotient_card : Nat.card ((D).anti ⧸ (classSign m hθ).ker) = Nat.card H := by
  have := finite_classSubgroup m hθ
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ
  exact Nat.card_congr ((classSignQuotient m hθ).trans e).toEquiv

end KFrame
end Langlands.Endoscopy.GeometricTransfer
