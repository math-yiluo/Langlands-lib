import Langlands.Stabilization.Geometric.Descent.ParameterPairs
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # The common torus and the inclusion of Weyl transformations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical Pointwise CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof Elliptic.DualRealization

variable {F : Type} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G} {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L} {W : Type} [Group W]
  [DistribMulAction W (centreRep (Elliptic.torusAction a))] {w : W} {g : ComplexGL L.n}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)

theorem Represents.normalizes (h : Represents (a := a) M w g) :
    g ∈ Subgroup.normalizer (M.embed a).range := by
  have hf {v : W} {k : ComplexGL L.n} (hk : Represents (a := a) M v k)
      (y : ComplexGL L.n) (hy : y ∈ (M.embed a).range) : k * y * k⁻¹ ∈ (M.embed a).range := by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨_, (hk.2 (addPoint a z)).symm⟩
  rw [Subgroup.mem_normalizer_iff]
  exact fun y => ⟨hf h y, fun hy => by simpa [mul_assoc] using hf h.inv _ hy⟩

/-- A matrix representative gives geometric conjugation on the original torus.
 The inverse matrix compensates for the contravariance of dual pullback. -/
theorem Represents.geometric (h : Represents (a := a) M w g) :
    ∃ e : (TC).obj a.torus ≅ (TC).obj a.torus,
      (∃ y, a.IsConjugationComparison K a y e) ∧
        ∀ z, g * M.embed a z * g⁻¹ = M.embed a (dualPullback a a e.hom z) := by
  obtain ⟨p, weights, hp⟩ := (M.isDual a).2.2.1
  obtain ⟨ℓ, hℓ⟩ := exists_latticeEquiv_of_conj (M.embed a) (M.embed a)
    (M.isDual a).1 (M.isDual a).1 p p weights weights hp hp g⁻¹
      (Subgroup.mem_normalizer_iff.mp h.inv.normalizes)
  have hs := isSplitTorus_algebraicClosure a.torus a.isMaximal.1
  obtain ⟨e, he⟩ := exists_iso_of_cocharacterEquiv hs hs ℓ
  have hpull (z : TorusDualPoints a) :
      g * M.embed a z * g⁻¹ = M.embed a (dualPullback a a e.hom z) := by
    have heq : dualPullback a a e.hom z = z.comp ℓ.toAddMonoidHom.toMultiplicative := by
      refine MonoidHom.ext fun v => ?_
      change z (Multiplicative.ofAdd (v.toAdd ≫ e.hom)) = z (Multiplicative.ofAdd (ℓ v.toAdd))
      rw [he]
    rw [heq]
    have hh := hℓ z
    rw [inv_inv] at hh
    calc
      _ = g * (g⁻¹ * M.embed a (z.comp ℓ.toAddMonoidHom.toMultiplicative) * g) * g⁻¹ := by rw [hh]
      _ = _ := by group
  exact ⟨e, (M.compare a a e).mpr ⟨g, h.1, hpull⟩, hpull⟩

namespace EllipticPresentation

variable [NumberField F] {x : rationalPoints G} (E : EllipticPresentation x)
  (hi : (G.pointCentralizer x).IsRepresentedBy i) (hI : IsConnectedReductive I)
  [IsSeparated G.X.hom]

/-- Use the very same torus with its map into the centralizer and the
 chosen simply connected derived cover of the centralizer. -/
abbrev centralizerChoice : Choice F I where
  torus := E.choice.torus
  inclusion := E.toCentralizer hi
  isMaximal := E.maximal hi
  derived := (chosenChoice F I hI).derived
  cover := (chosenChoice F I hI).cover
  derivedInclusion := (chosenChoice F I hI).derivedInclusion
  covering := (chosenChoice F I hI).covering
  isCover := (chosenChoice F I hI).isCover

local notation "b" => E.centralizerChoice hi hI

theorem centralizer_centre : centreInTorus hI (b) = E.descendantInTorus hi hI := rfl

/-- The common torus remains elliptic in the centralizer. -/
theorem centralizer_elliptic (hG : IsConnectedReductive G) : IsEllipticChoice F K (b) := by
  intro ν hν
  apply (b).corootMap_injective K
  rw [map_zero]
  apply E.fixed_zero hG
  · rw [← E.liftMap_comp hi hI hG]
    have he := (torusFundamental F K (b).torus (b).isMaximal.1).2.2 I hI (b) (𝟙 (b).torus)
      ((b).corootMap K ν)
    rw [show CommGroupScheme.groupHom (𝟙 (b).torus) = 𝟙 (b).torus.toGrp from rfl,
      Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at he
    have hz : (b).projection K ((b).corootMap K ν) = 0 :=
      (Submodule.Quotient.mk_eq_zero ((b).corootImage K)).mpr ⟨ν, rfl⟩
    rw [hz, map_zero] at he
    rw [show E.liftMap hi hI ((b).corootMap K ν) = 0 from he, map_zero]
  · intro σ
    exact ((b).corootMap_galois K σ ν).trans (congrArg ((b).corootMap K) (hν σ))

omit [NumberField F] in
/-- Geometric conjugation in the centralizer also conjugates in the ambient group. -/
theorem ambient_conjugation (e : (TC).obj E.choice.torus ≅ (TC).obj E.choice.torus)
    (y : rationalPoints ((GC).obj I)) (hy : (b).IsConjugationComparison K (b) y e) :
    E.choice.IsConjugationComparison K E.choice (rationalPoints.map ((GC).map i) y) e := by
  have hj : (b).inclusion ≫ i = E.choice.inclusion := E.toCentralizer_comp hi
  unfold Choice.IsConjugationComparison at hy ⊢
  rw [← hj, CategoryTheory.Functor.map_comp, Category.assoc, rationalPoints.map_apply,
    ← innerIso_hom_comp, ← Category.assoc, hy, Category.assoc]

omit [NumberField F] in
/-- The matrix action for the centralizer has an ambient representative.
 Only geometric normalizers and the coherent comparisons of the two dual
 models are needed. -/
theorem ambient_lift (M : DualModel F G L) (N : DualModel F I R) (w : matrixWeyl N (b)) :
    ∃ k, Represents (a := E.choice) M w k := by
  obtain ⟨u, hu⟩ := (matrixWeyl_full N (b)).lift w
  obtain ⟨e, ⟨y, hy⟩, he⟩ := hu.geometric
  obtain ⟨k, hk, hk'⟩ := (M.compare E.choice E.choice e).mp
    ⟨_, E.ambient_conjugation hi hI e y hy⟩
  refine ⟨k, hk, fun z => ?_⟩
  have heq : dualPullback (b) (b) e.hom (mulPoint E.choice z) = mulPoint E.choice (w • z) :=
    (N.isDual (b)).1 ((he (mulPoint E.choice z)).symm.trans (hu.2 z))
  exact (hk' (mulPoint E.choice z)).trans (congrArg (M.embed E.choice) heq)

end EllipticPresentation

end Langlands.Stabilization.Geometric.Descent.Parameter
