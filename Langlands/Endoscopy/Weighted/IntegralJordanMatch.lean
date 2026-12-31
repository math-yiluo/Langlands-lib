import Langlands.Endoscopy.Weighted.DiagramFrameSupport
import Langlands.Endoscopy.Weighted.DiagramFrameCommon
import Langlands.Endoscopy.Weighted.CommonTwists

/-! # Matching points with integral Jordan torsion -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}


set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A matching point whose torsion part belongs to the ambient unit.
There is no support condition on the unipotent factor. -/
def IntegralJordanMatch (R : CompactOrigin P.R H) (j : P.L.rows.regular) : Prop :=
  ∃ δ ∈ P.locus j, ∃ η₁ ∈ P.R.coset, ∃ u, IsTwistedJordan (residueChar F) P.R.space R.x δ η₁ u

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

include D₀ in
theorem integralJordanMatch : IntegralJordanMatch (P := P) R j := by
  obtain ⟨y⟩ := (B₀.enumeration.2.2 D₀.t D₀.reps).2.1
  let i := D₀.z.symm y
  let x := GeometricLie.extend (SeparableClosure F) D₀.lower.group D₀.x
  let q : D₀.Classes := Quotient.mk _ ⟨x.val, MulAction.mem_orbit_self _, x.property⟩
  exact ⟨_, D₀.family.classes.locus ⟨i, q⟩, _, (D₀.integral.row i q).unit,
    _, (D₀.integral.ambient i q).2⟩

end CommonTwists

open HyperspecialMatching LeviRealization

/-- The identity double class survives when the base is integral. -/
theorem survivor_of_integral_base (T : HyperspecialTwistData D.M B) (hu : T.base ∈ T.unit)
    {Y : Type} {t : Y → D.G.affinePoints 𝔸}
    (ht : TwistRepresentatives (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ T.I t) :
    Nonempty (DiagramSurvivors T t) := by
  have h1 : (1 : D.G.affinePoints 𝔸) ∈ twistLocus
      (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ T.I :=
    ⟨Subgroup.mem_top _, fun σ => by rw [smul_one, inv_one, one_mul]; exact T.I.one_mem⟩
  obtain ⟨y, g, hg, a, ha, he⟩ := ht.covers 1 h1
  refine ⟨⟨y, g, hg, ?_⟩⟩
  have hga : g * t y = a⁻¹ := eq_inv_of_mul_eq_one_left he.symm
  rw [hga, inv_inv, show B.conj a T.base = T.base from isotropy_le T ha]
  exact hu

/-- Recover the intersected integral level in the Levi from an ambient
unit test, retaining the given origin. -/
theorem geometric_unit (M : DiagramLeviModel C) (x : P.L.X) (hx : P.L.incl x ∈ P.R.coset) :
    C.coordinates.geometric x ∈ twistedCoset B
      (D.M.integralPoints.map (twistRationalMap F D.G)) (B.left O.x O.δ) := by
  obtain ⟨u, rfl⟩ := exists_left_origin M x
  rw [C.coordinates.incl, M.ambient] at hx
  obtain ⟨k, hk, he⟩ := hx
  have he' : k = (M.f u).val := (P.R.space.left_bijective P.R.point).injective he
  rw [he'] at hk
  exact ⟨_, ⟨u, (M.intersection u).mpr hk, rfl⟩, (geometric_left_origin M u).symm⟩

section Frame
attribute [local instance] DiagramFrame.Logarithm.affineG
variable [IsTopologicalGroup H] [T2Space H] {Q₁ : DiagramFrame D}
  {J : DiagramJordan D gamma} {l : Q₁.Logarithm J} {δ : X} {p₁ : l.Parameter O δ}

/-- Uniqueness of the Jordan factors puts the residual twist of any
rational frame for this point into the unit. -/
theorem survivor_of_jordan (M : DiagramLeviModel C) (x : P.L.X)
    (hb : WaldspurgerGroupBound F D.G) (pos : AmbientUnitPosition P R.i R.x)
    (he : C.coordinates.geometric x = δ) (hj : Q₁.Joins O gamma δ)
    (V : p₁.Family) {η₁ : P.R.X} {u : P.R.G}
    (hJ : IsTwistedJordan (residueChar F) P.R.space R.x (P.L.incl x) η₁ u)
    (hη : η₁ ∈ P.R.coset) : Nonempty {k // V.survives k} := by
  have hx := l.ambient_jordan M x hb pos (he.symm ▸ hj)
  have ht := ((twistedJordan _ (residueChar_prime F) P.R.space R.i R.x pos.realization).2
    _ _ _ hx).1 _ _ hJ
  apply survivor_of_integral_base p₁.residual.twist _ V.reps
  rw [p₁.residual.base, HyperspecialTwistData.unit, p₁.residual.origin, ← he,
    ← l.geometric_leviResidual M x]
  apply geometric_unit M
  rwa [ht.1]

end Frame
end Langlands.Endoscopy.Weighted.Unramified
