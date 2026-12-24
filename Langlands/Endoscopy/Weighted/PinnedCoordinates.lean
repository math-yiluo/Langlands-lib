import Langlands.Endoscopy.Weighted.PinnedLeviPower
import Langlands.Endoscopy.Weighted.AmbientTwist
import Langlands.Endoscopy.Weighted.IntegralMatching

/-! # Levi coordinates of a pinned integral model -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Position of the regular Levi and its twisted origin in the ambient
integral model, before choosing any matching row. -/
structure PinnedLevi (T : TwistedLeviModel A U m) (E : TwistChart U V) where
  origin : E.space U.origin = P.R.point
  compact : V.K = P.R.measure.K
  range : P.M = (E.ambient.toMonoidHom.comp (rationalPoints.map m)).range
  model : D.M = T.levi
  coroot : IsCorootCorrection T
  action : m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m
  base : P.L.X
  point : P.L.incl base = P.R.point
  incl : ∀ a x, P.L.incl (P.L.P.left a x) = P.R.space.left a.val (P.L.incl x)
  split : P.split ≤ P.R.space.centralizer P.R.point

namespace PinnedLevi
variable (J : PinnedLevi T E) (L : PinnedField T)

def originChart : CompactOrigin P.R L.Overgroup :=
  E.pinnedOrigin T J.origin _ (corootCorrection T J.coroot) L

theorem position : Nonempty (AmbientUnitPosition P (J.originChart L).i (J.originChart L).x) ∧
    HasExponentialDecomposition T ((J.originChart L).i.comp E.ambient.toMonoidHom)
      ((J.originChart L).x ∘ E.space) :=
  E.pinned_position T J.origin J.compact J.range _ (corootCorrection T J.coroot) L

/-- The rational Levi with the subspace topology of the original group. -/
def group : rationalPoints D.G ≃ₜ* P.M := by
  let f := E.ambient.toMonoidHom.comp (rationalPoints.map m)
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion m.hom.hom.left := T.isClosedSubgroup_hom
  have hf : IsEmbedding f := E.ambient.toHomeomorph.isEmbedding.comp
    (isClosedEmbedding_rationalPointMap F m.hom.hom).isEmbedding
  let g := f.codRestrict P.M (fun x => J.range.ge ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ he => hf.injective (congrArg Subtype.val he), fun y => ?_⟩
    obtain ⟨x, hx⟩ := J.range.le y.property
    exact ⟨x, Subtype.ext hx⟩
  let e₀ := MulEquiv.ofBijective g hg
  refine { e₀ with
    continuous_toFun := hf.continuous.subtype_mk _
    continuous_invFun := ?_ }
  apply hf.continuous_iff.mpr
  have h : f ∘ e₀.symm = (Subtype.val : P.M → P.R.G) := by
    funext t
    exact congrArg Subtype.val (e₀.apply_symm_apply t)
  change Continuous (f ∘ e₀.symm)
  rw [h]
  exact continuous_subtype_val

theorem intersection (x : rationalPoints D.G) : x ∈ D.M.integralPoints ↔
    (J.group x).val ∈ P.R.measure.K := by
  change _ ↔ E.ambient (rationalPoints.map m x) ∈ P.R.measure.K
  rw [← J.compact, E.mem, J.model]
  exact Iff.of_eq (congrArg (fun K : Subgroup (rationalPoints D.G) => x ∈ K) T.levelM.symm)

/-- The geometric image of the original rational Levi subgroup. -/
def extend : P.M →* D.G.affinePoints 𝔸 :=
  (twistRationalMap F D.G).comp J.group.symm.toMonoidHom

theorem extend_group (x : rationalPoints D.G) : J.extend (J.group x) = twistRationalMap F D.G x := by
  change twistRationalMap F D.G (J.group.symm (J.group x)) = _
  rw [J.group.symm_apply_apply]

theorem continuous_extend : Continuous J.extend := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := sepClosureNormedField F
  let := spectralNorm.normedAlgebra F Ω
  have h : IsInducing (algebraMap F Ω) := (algebraMap_isometry F Ω).isEmbedding.isInducing
  have he : IsEmbedding (twistRationalMap F D.G) :=
    IsEmbedding.subtypeVal.comp (GaloisPoint.rationalFixedHomeomorph F Ω D.G h).isEmbedding
  exact he.continuous.comp J.group.symm.continuous

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B}

/-- Relations between the geometric and integral origins, with the
rationality test for the entire twisted Levi coset. -/
structure Compatible (L : PinnedField T) (O : DiagramOrigin Z B) : Prop where
  action : O.originAut.asIso = T.δM
  correction : D.G.affinePointsTarget m 𝔸 O.x = (L.geometric L.t)⁻¹
  rational : ∀ y, Z.Rational ((B.chart O.δ).symm y) ↔
    y ∈ twistedCoset B (twistRationalMap F D.G).range (B.left O.x O.δ)

variable {L} (H : Compatible L O)

def geometric (O : DiagramOrigin Z B) (x : P.L.X) : X :=
  B.left (J.extend ((P.L.P.chart J.base).symm x)) (B.left O.x O.δ)

theorem geometric_base : J.geometric O J.base = B.left O.x O.δ := by
  have h : (P.L.P.chart J.base).symm J.base = 1 := by
    apply (P.L.P.chart J.base).injective
    rw [Equiv.apply_symm_apply]
    exact (P.L.P.one_left _).symm
  rw [geometric, h, map_one, B.one_left]

theorem geometric_left (a : P.M) (x : P.L.X) :
    J.geometric O (P.L.P.left a x) = B.left (J.extend a) (J.geometric O x) := by
  have h : (P.L.P.chart J.base).symm (P.L.P.left a x) = a * (P.L.P.chart J.base).symm x := by
    apply (P.L.P.chart J.base).injective
    rw [Equiv.apply_symm_apply]
    exact ((P.L.P.mul_left _ _ _).trans
      (congrArg (P.L.P.left a) ((P.L.P.chart J.base).apply_symm_apply x))).symm
  rw [geometric, h, map_mul, B.mul_left]
  rfl

include H in
theorem intertwines (a : P.M) :
    J.extend (P.L.P.ad J.base a) = B.ad (B.left O.x O.δ) (J.extend a) := by
  obtain ⟨u, rfl⟩ := J.group.surjective a
  have ha : P.L.P.ad J.base (J.group u) = J.group (T.leviAction u) := by
    apply (P.L.P.left_bijective J.base).injective
    apply P.L.injective
    change P.L.incl (P.L.P.left _ J.base) = P.L.incl (P.L.P.left _ J.base)
    rw [← P.L.P.right_eq_left_ad]
    have he := P.L.conj (J.group u) (P.L.P.left (J.group u) J.base)
    rw [TwistedSpace.conj, ← P.L.P.mul_left, inv_mul_cancel, P.L.P.one_left,
      J.incl, TwistedSpace.conj, ← P.R.space.mul_left, inv_mul_cancel, P.R.space.one_left] at he
    rw [he, J.incl, J.point, ← J.origin]
    change P.R.space.right _ (E.ambient (rationalPoints.map m u)) =
      P.R.space.left (E.ambient (rationalPoints.map m (T.leviAction u))) _
    rw [← E.right, ← E.left, T.twist, A.right_eq_left_ad]
  rw [ha, J.extend_group, J.extend_group]
  change twistRationalMap F D.G (rationalPoints.map T.δM.hom u) =
    (B.ad (B.left O.x O.δ)).toMonoidHom _
  rw [O.originAction, H.action]
  exact LeviCoverIndexProof.pointExtend_map (K := Ω) _ _

/-- Coordinates for every rational point, including power agreement
in the pinned ambient realization. -/
def coordinates : LeviCoordinates (G := D.G.affinePoints 𝔸) P (J.originChart L) B O.δ where
  incl := J.incl
  f := J.extend
  continuous := J.continuous_extend
  geometric := J.geometric O
  left := J.geometric_left
  right x a := by
    obtain ⟨b, rfl⟩ := (P.L.P.left_bijective J.base).surjective x
    change J.geometric O (P.L.P.right (P.L.P.left b J.base) a) = _
    rw [P.L.P.commute, P.L.P.right_eq_left_ad, J.geometric_left, J.geometric_left,
      J.geometric_left, J.geometric_base, J.intertwines H, B.commute, B.right_eq_left_ad]
  agreement := by
    obtain ⟨n, hn, u, h, h'⟩ := L.common_power O J.action H.correction J.coroot
    refine ⟨J.base, n, hn, J.group u, ?_, ?_⟩
    · change L.chart (E.space.symm (P.L.incl J.base)) ^ n =
        L.incl (E.ambient.symm (E.ambient (rationalPoints.map m u)))
      rw [J.point, ← J.origin, E.space.symm_apply_apply, E.ambient.symm_apply_apply, h]
    · rw [Function.comp_apply, MonoidHom.comp_apply, J.geometric_base, J.extend_group]
      exact h'

include H in
theorem rational (x : P.L.X) : Z.Rational ((B.chart O.δ).symm (J.geometric O x)) :=
  (H.rational _).mpr ⟨_, ⟨J.group.symm _, rfl⟩, rfl⟩

end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
