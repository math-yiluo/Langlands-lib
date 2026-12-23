import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.Characters
import Langlands.Endoscopy.Generic.Parameter

/-! # The outer action of a matrix normalizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Parameter

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]

/-- Project automorphisms to based automorphisms. Over the complex field the
correction to a pinned automorphism is conjugation by an actual point of `G`. -/
theorem exists_outerProjection (p : SplitPinning G) :
    ∃ π : CategoryTheory.Aut G →* p.basedRootDatumAut,
      (∀ g : rationalPoints G, π (Aut.of (G.innerIso g)) = 1) ∧
      ∀ σ : CategoryTheory.Aut G, ∃ g : rationalPoints G,
        p.basedRootDatumAutLift (π σ) = Aut.of (G.innerIso g) * σ := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence ℂ G p.isConnectedReductive
  obtain ⟨inn, π, hinn, -, hker, hπ⟩ := pinnedAutomorphismGroup ℂ G A p q hq
  refine ⟨π, fun g => ?_, fun σ => ?_⟩
  · change Aut.of (G.innerIso g) ∈ π.ker
    rw [hker]
    exact ⟨g ≫ q.hom.hom, (hinn _).trans (congrArg Aut.of
      (SplitPinning.innerAction_basePointIso_lift hq g))⟩
  · have hm : p.basedRootDatumAutLift (π σ) * σ⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, hπ, map_inv, mul_inv_cancel]
    rw [hker] at hm
    obtain ⟨x, hx⟩ := hm
    obtain ⟨g, rfl⟩ := hq.exists_basePoint_lift x
    rw [hinn, SplitPinning.innerAction_basePointIso_lift hq g] at hx
    exact ⟨g, (eq_mul_inv_iff_mul_eq.mp hx).symm⟩

variable {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

/-- A matrix implements a scheme automorphism on the complex points of `G`. -/
def Implements (x : ComplexGL n) (σ : CategoryTheory.Aut G) : Prop :=
  ∀ y : rationalPoints G,
    ρ.rationalMatrix (y ≫ σ.asIso.hom.hom.hom) = x * ρ.rationalMatrix y * x⁻¹

omit [IsAffineHom G.X.hom] in
theorem implements_inner (g : rationalPoints G) :
    Implements ρ (ρ.rationalMatrix g) (Aut.of (G.innerIso g)) := by
  intro y
  change ρ.rationalMatrix (y ≫ (G.innerIso g).hom.hom.hom) = _
  rw [comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv]

omit [IsAffineHom G.X.hom] in
theorem implements_mul {x x' : ComplexGL n} {σ σ' : CategoryTheory.Aut G}
    (h : Implements ρ x σ) (h' : Implements ρ x' σ') : Implements ρ (x * x') (σ * σ') := by
  intro y
  change ρ.rationalMatrix (y ≫ (σ'.asIso.hom ≫ σ.asIso.hom).hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc, h, h', mul_inv_rev]
  simp only [mul_assoc]

theorem implements_unique (hρ : IsClosedSubgroup ρ) (hG : IsConnectedReductive G)
    {x : ComplexGL n} {σ σ' : CategoryTheory.Aut G}
    (h : Implements ρ x σ) (h' : Implements ρ x σ') : σ = σ' := by
  have := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ G.X.hom
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  exact fun y => ρ.rationalMatrix_injective ((h y).trans (h' y).symm)

/-- Given individual algebraic lifts of conjugation, the matrix normalizer acts
on the based root datum, trivially on the matrix subgroup itself. The pinned
lift of every outer action is implemented by a matrix in the same coset. -/
theorem exists_normalizerAction (p : SplitPinning G) (hρ : IsClosedSubgroup ρ)
    (hlift : ∀ x : ComplexGL n, x ∈ Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)) →
      ∃ e : G ≅ G, ∀ y : rationalPoints G,
        ρ.rationalMatrix (y ≫ e.hom.hom.hom) = x * ρ.rationalMatrix y * x⁻¹) :
    ∃ π : Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n)) →* p.basedRootDatumAut,
      (∀ x, x.val ∈ ρ.rationalMatrix.range → π x = 1) ∧
      ∀ x, ∃ g : rationalPoints G,
        Implements ρ (ρ.rationalMatrix g * x.val) (p.basedRootDatumAutLift (π x)) := by
  let N := Subgroup.normalizer (ρ.rationalMatrix.range : Set (ComplexGL n))
  have h : ∀ x : N, ∃ σ : CategoryTheory.Aut G, Implements ρ x.val σ := by
    intro x
    obtain ⟨e, he⟩ := hlift x.val x.property
    exact ⟨Aut.of e, he⟩
  choose f hf using h
  let α : N →* CategoryTheory.Aut G := {
    toFun := f
    map_one' := implements_unique ρ hρ p.isConnectedReductive (hf 1) (by
      intro y
      change ρ.rationalMatrix (y ≫ (𝟙 G : G ⟶ G).hom.hom) = 1 * ρ.rationalMatrix y * 1⁻¹
      simp)
    map_mul' x y := implements_unique ρ hρ p.isConnectedReductive (hf (x * y))
      (implements_mul ρ (hf x) (hf y)) }
  obtain ⟨π, hi, hp⟩ := exists_outerProjection p
  refine ⟨π.comp α, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨g, hg⟩ := hx
    have he : α x = Aut.of (G.innerIso g) := implements_unique ρ hρ p.isConnectedReductive
      (hf x) (hg ▸ implements_inner ρ g)
    rw [MonoidHom.comp_apply, he, hi]
  · obtain ⟨g, hg⟩ := hp (α x)
    refine ⟨g, ?_⟩
    rw [MonoidHom.comp_apply, hg]
    exact implements_mul ρ (implements_inner ρ g) (hf x)

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
