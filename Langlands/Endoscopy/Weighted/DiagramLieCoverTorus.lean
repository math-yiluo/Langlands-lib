import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality

/-! # Toral tangent vectors along a pinned maximal torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLieCoverTorus

open StableToralClassProof Ngo

section Coord

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : Type} [CommRing A] [Algebra k A]

theorem cv_fst (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (Lie.characterValue χ ξ.val : DualNumber A).fst = 1 := by
  have h := CocharacterDatum.characterValue_affineMap χ (TrivSqZeroExt.fstHom k A A) ξ.val
  have h1 : Lie.affineMap T.toGrp (TrivSqZeroExt.fstHom k A A) ξ.val = 1 := ξ.property
  rw [h1, CocharacterDatum.characterValue_one] at h
  exact (congrArg Units.val h).symm

theorem coord_mul (ξ ζ : lieKernel T.toGrp A) (χ : characterLattice T) :
    coord (ξ * ζ) χ = coord ξ χ + coord ζ χ := by
  unfold coord
  change (Lie.characterValue χ (ξ.val * ζ.val) : DualNumber A).snd = _
  rw [CocharacterDatum.characterValue_mul, Units.val_mul, TrivSqZeroExt.snd_mul,
    cv_fst ξ, cv_fst ζ]
  simp [add_comm]

theorem coord_scale (c : A) (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    coord (lieKernelScale T.toGrp c ξ) χ = c * coord ξ χ := by
  unfold coord
  rw [lieKernelScale_val, CocharacterDatum.characterValue_affineMap]
  exact GeneralLinear.DualNumber.epsilonScale_snd c _

end Coord

section Tangent

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The tangent vector of the split torus with prescribed coordinates. -/
def tangent (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K) :
    lieKernel d.toSplitPinning.torus.toGrp K :=
  Classical.choose (exists_coord d X)

theorem coord_tangent (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K)
    (χ : characterLattice d.toSplitPinning.torus) : coord (tangent d X) χ = X χ :=
  Classical.choose_spec (exists_coord d X) χ

theorem tangent_eq (d : GaloisPinningData F K G) {X : ToralPoint (pinningDatum d) K}
    {t : lieKernel d.toSplitPinning.torus.toGrp K} (ht : ∀ χ, coord t χ = X χ) :
    tangent d X = t :=
  coord_injective d.isSplitTorus fun χ => (coord_tangent d X χ).trans (ht χ).symm

theorem toralVector_mul (d : GaloisPinningData F K G)
    (ξ ζ : lieKernel d.toSplitPinning.torus.toGrp K) :
    toralVector d.toSplitPinning (ξ * ζ) =
      toralVector d.toSplitPinning ξ + toralVector d.toSplitPinning ζ :=
  congrArg Additive.ofMul ((Lie.targetMap d.toSplitPinning.inclusion K).map_mul ξ ζ)

theorem toralVector_scale (d : GaloisPinningData F K G) (c : K)
    (ξ : lieKernel d.toSplitPinning.torus.toGrp K) :
    toralVector d.toSplitPinning (lieKernelScale _ c ξ) =
      c • toralVector d.toSplitPinning ξ := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.assoc _ _ _

/-- The rational-structure Lie vector attached to a toral point. -/
def vec (d : GaloisPinningData F K G) :
    ToralPoint (pinningDatum d) K →ₗ[K] Additive (lieKernel G K) where
  toFun X := Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning (tangent d X))
  map_add' X X' := by
    rw [tangent_eq d (X := X + X') (t := tangent d X * tangent d X') fun χ => by
      rw [coord_mul, coord_tangent, coord_tangent]
      rfl, toralVector_mul, map_add]
  map_smul' c X := by
    rw [tangent_eq d (X := c • X) (t := lieKernelScale _ c (tangent d X)) fun χ => by
      rw [coord_scale, coord_tangent]
      rfl, toralVector_scale, map_smul]
    rfl

theorem vec_eq (d : GaloisPinningData F K G) {X : ToralPoint (pinningDatum d) K}
    {t : lieKernel d.toSplitPinning.torus.toGrp K} (ht : ∀ χ, coord t χ = X χ) :
    vec d X = Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t) := by
  change Lie.kernelBaseChangeLinearEquiv F K G K
    (toralVector d.toSplitPinning (tangent d X)) = _
  rw [tangent_eq d ht]

theorem mem_iff_vec (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K)
    (Y : Additive (lieKernel G F)) :
    Y ∈ stableToralClass d X ↔ ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) = vec d X := by
  rw [mem_iff]
  constructor
  · rintro ⟨t, ht, g, hg⟩
    exact ⟨g, hg.trans (vec_eq d ht).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨tangent d X, coord_tangent d X, g, hg⟩

theorem vec_cocharacter (d : GaloisPinningData F K G) (y : (pinningDatum d).Y) :
    vec d (diagramToralPoint (pinningDatum d) K ((1 : K) ⊗ₜ[ℤ] y)) =
      Lie.kernelBaseChangeLinearEquiv F K G K
        (toralVector d.toSplitPinning (Lie.cocharacterTangent y)) := by
  refine vec_eq d fun χ => ?_
  refine Eq.trans ?_ (DiagramLieCoverLattice.toral_tmul (D := pinningDatum d) (1 : K) y χ).symm
  rw [one_mul]
  refine (Lie.characterValue_cocharacterTangent_snd χ y).trans ?_
  exact congrArg (fun L : characterLattice d.toSplitPinning.torus →ₗ[ℤ]
      cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] ℤ => ((L χ y : ℤ) : K))
    d.toSplitPinning.isRootDatum.1.symm

/-- A cocharacter killed by every root is a central cocharacter of the split group. -/
theorem isCentral_cocharacter (d : GaloisPinningData F K G) {z : (pinningDatum d).Y}
    (hz : z ∈ centralLattice (pinningDatum d)) :
    IsCentral (CommGroupScheme.groupHom z ≫ d.toSplitPinning.inclusion) := by
  have hG := d.toSplitPinning.isConnectedReductive
  have := hG.smooth
  have := hG.connectedSpace
  refine rootAnnihilatorCentrality K _ d.toSplitPinning.torus d.toSplitPinning.isSplitTorus
    d.toSplitPinning.inclusion z ?_
  intro α hα
  rw [relativeRoots_eq_roots, ← d.toSplitPinning.isRootDatum.2.1] at hα
  obtain ⟨j, rfl⟩ := hα
  rw [← d.toSplitPinning.isRootDatum.1]
  exact DiagramCentersProof.mem_centralLattice.mp hz j

/-- The adjoint action fixes the tangent vector of a central cocharacter. -/
theorem adjoint_central_tangent (d : GaloisPinningData F K G) {z : (pinningDatum d).Y}
    (hz : z ∈ centralLattice (pinningDatum d)) (g : Lie.AffinePoints G_K K) :
    adjoint G_K K g (toralVector d.toSplitPinning (Lie.cocharacterTangent z)) =
      toralVector d.toSplitPinning (Lie.cocharacterTangent z) := by
  have hmem := isCentral_cocharacter d hz _ (Lie.gmInfinitesimal (1 : K)).val
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  have hc := (commute_of_mem_center hmem (Lie.constant G_K g)).eq
  change Lie.constant G_K g * ((Lie.gmInfinitesimal (1 : K)).val ≫
      (CommGroupScheme.groupHom z ≫ d.toSplitPinning.inclusion).hom.hom) *
      (Lie.constant G_K g)⁻¹ = (Lie.gmInfinitesimal (1 : K)).val ≫
      (CommGroupScheme.groupHom z ≫ d.toSplitPinning.inclusion).hom.hom
  rw [← hc, mul_inv_cancel_right]

theorem adjoint_vec_central (d : GaloisPinningData F K G) {z : (pinningDatum d).Y}
    (hz : z ∈ centralLattice (pinningDatum d)) (g : Lie.AffinePoints G K) :
    adjoint G K g (vec d (diagramToralPoint (pinningDatum d) K ((1 : K) ⊗ₜ[ℤ] z))) =
      vec d (diagramToralPoint (pinningDatum d) K ((1 : K) ⊗ₜ[ℤ] z)) := by
  rw [vec_cocharacter, ← (Lie.affineBaseChangeEquiv F K G K).apply_symm_apply g,
    ← Lie.kernelBaseChangeLinearEquiv_adjoint, adjoint_central_tangent d hz]

/-- The adjoint action fixes the Lie vector of every central toral point. -/
theorem adjoint_vec_centralVector (d : GaloisPinningData F K G)
    (y : DiagramCenter K (pinningDatum d)) (g : Lie.AffinePoints G K) :
    adjoint G K g (vec d (diagramCentralVector d y)) = vec d (diagramCentralVector d y) := by
  let L : DiagramCenter K (pinningDatum d) →ₗ[K] Additive (lieKernel G K) :=
    vec d ∘ₗ diagramToralPoint (pinningDatum d) K ∘ₗ
      (centralLattice (pinningDatum d)).subtype.baseChange K
  have h := DiagramCentersProof.tensor_ext K (F := adjoint G K g ∘ₗ L) (G := L) fun m => by
    simp only [L, LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]
    exact adjoint_vec_central d m.property g
  exact LinearMap.congr_fun h y

/-- A fixed central class has exactly one rational member, and it is geometrically central. -/
theorem central_iff [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F K G) (y : DiagramCenter K (pinningDatum d)) :
    IsFixedToralClass d (diagramCentralVector d y) ↔ ∃! Z, IsDiagramCentralLie d y Z := by
  have hW := adjoint_vec_centralVector d y
  constructor
  · intro hX
    have hfix : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear G σ.toAlgHom
        (vec d (diagramCentralVector d y)) = vec d (diagramCentralVector d y) := by
      intro σ
      obtain ⟨g, hg⟩ := galois_conj_of_fixed d hX (coord_tangent d _) σ
      have hg' : adjoint G K g (lieKernelMapLinear G σ.toAlgHom
          (vec d (diagramCentralVector d y))) = vec d (diagramCentralVector d y) := hg
      rw [← adjoint_inv_apply g (lieKernelMapLinear G σ.toAlgHom _), hg', hW]
    obtain ⟨Z, hZ'⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K G
      ⟨vec d (diagramCentralVector d y), hfix⟩
    have hZ : lieKernelMapLinear G (Algebra.ofId F K) Z = vec d (diagramCentralVector d y) := hZ'
    have hmem : IsDiagramCentralLie d y Z := by
      refine ⟨(mem_iff_vec d _ Z).mpr ⟨1, ?_⟩, fun g => ?_⟩
      · rw [map_one, Module.End.one_apply, hZ]
      · rw [hZ, hW]
    refine ⟨Z, hmem, fun Z' hZ' => ?_⟩
    apply Lie.lieKernelMapLinear_base_injective F K G
    obtain ⟨g, hg⟩ := (mem_iff_vec d _ Z').mp hZ'.1
    rw [hZ, ← hg, hZ'.2 g]
  · rintro ⟨Z, hZ, -⟩
    exact fixed_of_mem d hZ.1

end Tangent

end DiagramLieCoverTorus

end Langlands.Endoscopy.Weighted
