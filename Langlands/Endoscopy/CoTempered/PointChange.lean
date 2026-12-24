import Langlands.Endoscopy.CoTempered.DiagonalIntegral
import Langlands.Endoscopy.CoTempered.ValuationChange
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Rational.ParabolicRootPresentationAmbientTransport

/-! # Conjugation on parabolic point series -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  {M M' P P' U U' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [IsAffine M'.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M' ⟶ P'}
  {a : A.toGrp ⟶ M} {a' : A'.toGrp ⟶ M'} {n : U ⟶ P} {n' : U' ⟶ P'}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a')
  {b : ℕ+} {k : ℕ}

local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints
local notation "lev" => parabolicLeviPointSubgroup p l
local notation "lev'" => parabolicLeviPointSubgroup p' l'

namespace Valuations
variable (d : IsSemidirectDecomposition (pts(p)) (parabolicLeviPointSubgroup p l) (pts(n ≫ p)))
  (c : IsClosed (pts(n ≫ p) : Set (rationalPoints G)))
  (d' : IsSemidirectDecomposition (pts(p')) (parabolicLeviPointSubgroup p' l') (pts(n' ≫ p')))
  (c' : IsClosed (pts(n' ≫ p') : Set (rationalPoints G)))
  (g : rationalPoints G) (i : M ≅ M')
  (hi : i.hom ≫ l' ≫ p' = (l ≫ p) ≫ (G.innerIso g).hom)

local notation "src" => (⟨pts(p), lev, pts(n ≫ p), d, c⟩ : Parabolic (rationalPoints G))
local notation "tgt" => (⟨pts(p'), lev', pts(n' ≫ p'), d', c'⟩ : Parabolic (rationalPoints G))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine M.X.left] [IsAffine M'.X.left] [IsAffineHom G.X.hom] in
include hi in
private theorem conjugates (x : rationalPoints M) :
    rationalPoints.map (l' ≫ p') (rationalPoints.map i.hom x) =
    g * rationalPoints.map (l ≫ p) x * g⁻¹ := by
  calc
    _ = rationalPoints.map (i.hom ≫ l' ≫ p') x := by
      exact Category.assoc x i.hom.hom.hom (l' ≫ p').hom.hom
    _ = rationalPoints.map (G.innerIso g).hom (rationalPoints.map (l ≫ p) x) := by
      rw [hi]
      exact (Category.assoc x (l ≫ p).hom.hom (G.innerIso g).hom.hom.hom).symm
    _ = _ := by rw [rationalPoints_map_innerIso]; rfl

/-- Construct the representative between the two point parabolics
from the algebraic identification of Levi embeddings. -/
def pointLift : Lift src tgt where
  rep := g
  carries x := by
    change x ∈ pts(l ≫ p) ↔ g * x * g⁻¹ ∈ pts(l' ≫ p')
    rw [SubgroupFunctor.rationalPoints_range, SubgroupFunctor.rationalPoints_range]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨rationalPoints.map i.hom m, conjugates g i hi m⟩
    · rintro ⟨m, hm⟩
      refine ⟨rationalPoints.map i.inv m, ?_⟩
      have hh := conjugates g i hi (rationalPoints.map i.inv m)
      have h : rationalPoints.map i.hom (rationalPoints.map i.inv m) = m := by
        simp only [rationalPoints.map_apply, Category.assoc]
        change m ≫ (i.inv ≫ i.hom).hom.hom = m
        rw [i.inv_hom_id]
        exact Category.comp_id _
      rw [h, hm] at hh
      exact mul_left_cancel (mul_right_cancel hh.symm)

local notation "w₀" => pointLift d c d' c' g i hi

variable [Smooth G.X.hom]

theorem pointLift_levi (x : lev) :
    (parabolicLeviPointHomeomorph r').symm ((w₀).levi x) =
    rationalPoints.map i.hom ((parabolicLeviPointHomeomorph r).symm x) := by
  apply (parabolicLeviPointHomeomorph r').injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [parabolicLeviPointHomeomorph_apply_coe, conjugates g i hi,
    ← parabolicLeviPointHomeomorph_apply_coe r, ContinuousMulEquiv.apply_symm_apply]
  rfl

variable (δ : Index b k → rationalCharacters M) (δ' : Index b k → rationalCharacters M')
  (hδ : ∀ j, characterRestrict i.hom (δ' j) = δ j)

include hδ in
theorem pointLift_orders (x : lev) :
    (rational r' δ').H ((w₀).levi x) = (rational r δ).H x := by
  apply Multiplicative.toAdd.injective
  ext j
  change (rationalCharacterValuation M'
    ((parabolicLeviPointHomeomorph r').symm ((w₀).levi x))).toAdd (δ' j) =
    (rationalCharacterValuation M ((parabolicLeviPointHomeomorph r).symm x)).toAdd (δ j)
  rw [pointLift_levi r r' d c d' c' g i hi, ← rationalCharacterValuation_characterRestrict, hδ]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] in
private theorem point_preimage {T : GroupScheme (Spec (CommRingCat.of F))}
    (j : T ⟶ G) (x : rationalPoints G) :
    g * x * g⁻¹ ∈ pts(j) ↔ x ∈ pts(j ≫ (G.innerIso g).inv) := by
  rw [SubgroupFunctor.rationalPoints_range, SubgroupFunctor.rationalPoints_range,
    ← G.innerIso_inv_hom, rationalPoints_range_comp_innerIso, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · intro hx
    exact ⟨_, hx, by group⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using hy

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine M.X.left] [IsAffine M'.X.left] [IsAffineHom G.X.hom] [Smooth G.X.hom] in
include hi in
theorem pointLift_commonLevi :
    l ≫ p = (i.hom ≫ l') ≫ p' ≫ (G.innerIso g).inv := by
  rw [Category.assoc, ← Category.assoc l', ← Category.assoc i.hom, hi,
    Category.assoc (l ≫ p), Iso.hom_inv_id, Category.comp_id]

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hP : IsClosed (pts(p) : Set (rationalPoints G)))
  (hP' : IsClosed (pts(p') : Set (rationalPoints G)))
  (hPK : ∀ x : rationalPoints G, ∃ y : pts(p), ∃ k : K,
    x = (y : rationalPoints G) * (k : rationalPoints G))
  (hP'K : ∀ x : rationalPoints G, ∃ y : pts(p'), ∃ k : K,
    x = (y : rationalPoints G) * (k : rationalPoints G))
  (hr : Continuous d.projection) (hr' : Continuous d'.projection)
  (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))
  (σ : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p' l'))
  (E : ((pointLift d c d' c' g i hi).act π.representation).Equiv σ.representation)

local notation "X₀" => pointSeries r δ d c K hK hP hPK hr π
local notation "Y₀" => pointSeries r' δ' d' c' K hK hP' hP'K hr' σ

/-- Weyl change on the rational point series with the indexed rational
characters transported along the Levi isomorphism. -/
def pointChange : (X₀).WeylChange Y₀ :=
  change (P := src) (Q := tgt) (K := K) (b := b) (k := k) hP hP'
    (isClosed_parabolicLeviPointSubgroup r) (isClosed_parabolicLeviPointSubgroup r')
    hr hr' hK hPK hP'K π σ (rational r δ) (rational r' δ') w₀ E rfl
    (pointLift_orders r r' d c d' c' g i hi δ δ' hδ)

local notation "C₀" => pointChange r r' d c d' c' g i hi δ δ' hδ K hK hP hP' hPK hP'K hr hr' π σ E

theorem pointChange_rep : (C₀).w.rep = g := rfl

theorem pointChange_apply (x : Parameters b k) (v : π) : (C₀).identify x v = E v := rfl

theorem pointChange_parabolic :
    (C₀).w.pullback.P = pts(p' ≫ (G.innerIso g).inv) := by
  ext x
  exact ((C₀).w.transports_pullback.parabolic x).trans (point_preimage g p' x)

theorem pointChange_radical :
    (C₀).w.pullback.N = pts(n' ≫ p' ≫ (G.innerIso g).inv) := by
  rw [← Category.assoc]
  ext x
  exact ((C₀).w.transports_pullback.radical x).trans (point_preimage g (n' ≫ p') x)

end Valuations
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
