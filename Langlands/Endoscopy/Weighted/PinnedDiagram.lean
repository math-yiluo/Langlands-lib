import Langlands.Endoscopy.Weighted.PinnedCoordinates

/-! # The corrected geometric origin and the Levi unit test -/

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

namespace PinnedLevi

/-- The twisted Levi over the separable closure, based at the rational origin. -/
def space (T : TwistedLeviModel A U m) :
    TwistedSpace (D.G.affinePoints 𝔸) (D.G.affinePoints 𝔸) :=
  TwistedSpace.ofAut {
    toFun := D.G.affinePointsTarget T.δM.hom 𝔸
    invFun := D.G.affinePointsTarget T.δM.inv 𝔸
    left_inv := by
      intro x
      simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
        Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    right_inv := by
      intro x
      simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
        Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    map_mul' := map_mul _ }

theorem action_one (T : TwistedLeviModel A U m) :
    ((space T).ad 1).toMonoidHom = D.G.affinePointsTarget T.δM.hom 𝔸 := by
  apply MonoidHom.ext
  intro x
  apply ((space T).left_bijective 1).injective
  change (space T).left ((space T).ad 1 x) 1 = _
  rw [← (space T).right_eq_left_ad]
  change 1 * D.G.affinePointsTarget T.δM.hom 𝔸 x = D.G.affinePointsTarget T.δM.hom 𝔸 x * 1
  rw [mul_one, one_mul]

/-- The reference torus is the torus of the integral pinning, and the
endoscopic torus map respects the ambient center. -/
structure Reference (T : TwistedLeviModel A U m) : Prop where
  center : D.MapsCenter m
  torus : let b := baseMap F (inertiaFixedField F)
          ∃ e : (CommGroupScheme.baseChange b).obj D.T ≅ T.pinning.pin.torus,
            CommGroupScheme.groupHom e.hom ≫ T.pinning.inLevi = (GroupScheme.baseChange b).map D.t

variable (J : PinnedLevi T E) (L : PinnedField T)

/-- The torus element, cocycle, and twisted origin, retaining the unit
test in the original ambient group. -/
structure Correction (L : PinnedField T) where
  t : affinePoints D.T.toGrp 𝔸
  unit : t ∈ unramifiedUnit D.Q
  Z : DiagramCentralCocycle D
  O : DiagramOrigin Z (space T)
  coboundary : ∀ σ : Ω ≃ₐ[F] Ω, Z.z.val σ = t * (σ • t)⁻¹
  base : O.δ = (space T).left (affinePointsTarget D.T.toGrp D.t 𝔸 t) 1
  inverse : O.x = (affinePointsTarget D.T.toGrp D.t 𝔸 t)⁻¹
  compatible : Compatible L O
  test : ∀ u : rationalPoints D.G,
    A.left (rationalPoints.map m u) U.origin ∈ twistedCoset A U.K U.origin ↔
      ((space T).chart O.δ).symm ((space T).left (twistRationalMap F D.G u) 1) ∈
        unramifiedUnit D.M

include J in
theorem exists_correction (ho : DiagramPinnedOriginStatement.{0,w,0}) (h : Reference T) :
    Nonempty (Correction L) := by
  obtain ⟨t, ht, ht', Z, O, hz, hd, hx, ha, hr, hu⟩ :=
    ho T J.coroot J.model h.center J.action h.torus (space T) 1 (action_one T)
  refine ⟨⟨t, ht, Z, O, hz, hd, hx, ⟨ha, ?_, ?_⟩, hu⟩⟩
  · rw [hx, map_inv, ht', L.geometric_correction]
  · have he : (space T).left O.x O.δ = 1 := by
      rw [hx, hd, ← (space T).mul_left, inv_mul_cancel, (space T).one_left]
    rw [he]
    exact hr

variable {L} (C : Correction L)

theorem Correction.origin : (space T).left C.O.x C.O.δ = 1 := by
  rw [C.inverse, C.base, ← (space T).mul_left, inv_mul_cancel, (space T).one_left]

theorem unit_iff (x : P.L.X) : P.L.incl x ∈ P.R.coset ↔
    ((space T).chart C.O.δ).symm (J.geometric C.O x) ∈ unramifiedUnit D.M := by
  obtain ⟨a, rfl⟩ := (P.L.P.left_bijective J.base).surjective x
  obtain ⟨u, rfl⟩ := J.group.surjective a
  change P.L.incl (P.L.P.left (J.group u) J.base) ∈ P.R.coset ↔ _
  rw [J.incl, J.point, J.geometric_left, J.geometric_base, C.origin, J.extend_group, ← C.test]
  have hi : P.R.space.left (J.group u).val P.R.point ∈ P.R.coset ↔
      (J.group u).val ∈ P.R.measure.K :=
    (P.R.space.chart P.R.point).injective.mem_set_image
  rw [hi]
  change E.ambient (rationalPoints.map m u) ∈ P.R.measure.K ↔ _
  rw [← J.compact, E.mem]
  exact ((A.left_bijective U.origin).injective.mem_set_image).symm

/-- Data on the endoscopic side and the forward direction of geometric
matching for the diagram test in the original Levi. -/
structure Target (J : PinnedLevi T E) (C : Correction L) where
  point : P.L.X' → D.H.affinePoints 𝔸
  rational : ∀ x, C.Z.RationalH (point x)
  joins : ∀ k x y, P.L.U.diagram k y x →
    ∃ S : DiagramFrame D, S.Joins C.O (point y) (J.geometric C.O x)

variable {J C} (R : Target J C)

def Target.diagram : DiagramLevi P (J.originChart L) C.O where
  coordinates := J.coordinates C.compatible
  target := R.point
  source_rational := J.rational C.compatible
  target_rational := R.rational
  frame := R.joins

def Target.model : DiagramLeviModel R.diagram where
  f := J.group.toMulEquiv
  continuous := J.group.continuous
  intersection := J.intersection
  geometric := J.extend_group
  origin := J.base
  ambient := J.point
  integral := J.geometric_base (O := C.O)
  split := J.split

theorem Target.ambient {j : P.L.rows.regular} {ε : D.H.affinePoints 𝔸}
    {Q : DiagramUnramified C.O ε} {ℓ : RationalLevi P Q.point.twist}
    {W : DiagramExponential D.G} {z : Additive (lieKernel D.G Ω)}
    (h : DiagramRowRealization R.diagram R.model j ℓ W z) : AmbientTwist ℓ T E where
  group := MonoidHom.ext fun u => (h.group u).symm
  origin := J.origin
  action := by rw [Q.point.action, C.compatible.action]
  model := J.model.symm

end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
