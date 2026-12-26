import Langlands.Endoscopy.Weighted.CommonInitialSplit

/-! # Exponential representatives of a single shifted class -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ShiftedClass
open GroupScheme RationalLie GeometricLie SimultaneousTransfer Nonstandard StableOrbit
open GaloisPointComparison LeviCoverIndexProof CentralProjection LocalDuality
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie RationalLie

universe a b d e l s

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  (B : ShiftedClass M X) {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,e,l} F} {q : Q.L.rows.regular}

local notation "Ω" => SeparableClosure F

/-- Exponential data at one twist. The ordinary representatives are indexed
    as in the original group sum. No choice of a splitting field enters here. -/
structure ExponentialRow (S : SurvivingClasses Q q J) (y : Fin n) (i : B.n.group ⟶ G) where
  projection : B.Projection
  equiv : rationalPoints G ≃* Q.M
  injective : Function.Injective (rationalPoints.map i)
  x : J y → B.n.lie
  reps : LieOrbitRepresentatives (rationalPoints B.n.group) B.locus x
  η₀ : Q.L.X
  u : J y → rationalPoints G
  lift : ∀ t, Q.L.incl (Q.L.P.left (equiv (u t)) η₀) = S.ϕ ⟨y,t⟩
  finite : LocallyOfFiniteType G.X.hom
  E : DiagramExponential G
  image : ∀ t, DiagramExpPair G (leviLieTransport Ω i (x t)) (pointExtend F Ω G (u t))
  upper : DiagramExponential M.group
  domain : -(extend Ω M.group X).val ∈ upper.domain

namespace ExponentialRow
variable {B} {S : SurvivingClasses Q q J} {y : Fin n} {i : B.n.group ⟶ G}
  (D : B.ExponentialRow S y i)

def intoLevi := D.equiv.toMonoidHom.comp (rationalPoints.map i)

def incl := Q.M.subtype.comp D.intoLevi

theorem incl_injective : Function.Injective D.incl :=
  Subtype.val_injective.comp (D.equiv.injective.comp D.injective)

/-- The projection onto the covering Levi uses the given representatives downstairs. -/
def refinement : SCRefinement.{a,0,s} Q.R.G (J y) where
  R := rationalPoints B.n.group
  S := rationalPoints M.group
  V := B.n.lie
  W := M.lie
  actSC := D.projection.act
  incl := D.incl
  incl_injective := D.incl_injective
  π := B.π
  C := B.locus
  pr := D.projection.pr
  X := D.x
  stable := D.projection.stable
  equivariant := D.projection.equivariant
  injective := (D.projection.refinement D.incl D.incl_injective).injective
  reps := D.reps
  Z := schemeCenterPoints B.n.group
  central := D.projection.central
  finite := D.projection.index

theorem levi : D.refinement.incl.range ≤ Q.M := by
  rintro _ ⟨t, rfl⟩
  exact (D.intoLevi t).property

def presentation : B.Presentation D.refinement (fun v => v) where
  coord := id
  mem _ h := h
  unshift := D.projection.left

abbrev fromCover (i : B.n.group ⟶ G) := M.group.affinePointsTarget
  (B.D.f ≫ i) (CommAlgCat.of F Ω)

abbrev initial (i : B.n.group ⟶ G) := leviLieTransport Ω i B.basePoint

theorem initial_domain : initial (B := B) i ∈ D.E.domain := by
  obtain ⟨t, _⟩ := D.reps.covers _ B.base_mem
  obtain ⟨g, _, hg⟩ := D.projection.exists_transporter i (D.x t) (D.reps.mem t)
  let a := fromCover (B := B) i g.val
  have ha := D.E.stable a⁻¹ _ ((D.E.graph _ _).mp (D.image t)).1
  change leviLieTransport Ω i (D.x t) = a • initial (B := B) i at hg
  rwa [hg, inv_smul_smul] at ha

/-- Rationality follows by descent of the exponential at the shifted vector. -/
def initialPoint : {a : rationalPoints G // pointExtend F Ω G a = D.E.exp (initial (B := B) i)} := by
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply Classical.indefiniteDescription
  apply exists_pointExtend_eq
  intro σ
  change σ • D.E.exp (initial (B := B) i) = _
  rw [D.E.galois σ _ D.initial_domain]
  exact congrArg D.E.exp ((extend Ω G (Lie.targetMapLinear i F B.basePoint)).property σ)

/-- The covering component is in the geometric stabilizer and the residual
    component commutes with the entire covering group. -/
structure Split where
  b : isotropy (Points Ω M.group) (extend Ω M.group X)
  fixed : ∀ σ : Ω ≃ₐ[F] Ω, σ • b.val = b.val
  shift : Points Ω G
  commute : ∀ g, Commute shift (fromCover (B := B) i g)
  base : D.E.exp (initial (B := B) i) = fromCover (B := B) i b.val * shift

/-- Exponentiate the negative covering component and remove it from the
    ambient exponential. The remaining Lie direction is central. -/
def split : D.Split := by
  let x := (extend Ω M.group X).val
  let v := D.upper.exp (-x)
  let f := B.D.f ≫ i
  let V := Lie.targetMapLinear f Ω x
  let π := fromCover (B := B) i
  let Y := initial (B := B) i
  have hk : -V ∈ D.E.domain ∧ D.E.exp (-V) = π v := by
    have h := (diagramGeometricExp G D.finite).2.1 _ f _ _
      ((D.upper.graph _ _).mpr ⟨D.domain, rfl⟩)
    rw [map_neg] at h
    exact (D.E.graph _ _).mp h
  have hc : ∀ g, π g • (Y - V) = Y - V := fun g => shift_sub_fixed (B := B) i g
  have hv : D.E.exp (-V) • (Y - V) = Y - V := by rw [hk.2, hc]
  refine ⟨⟨v⁻¹, ?_⟩, ?_, DiagramExp.residual D.E Y V,
    fun g => DiagramExp.residual_commutes D.E _ _ D.initial_domain hk.1 hv _ (hc g), ?_⟩
  · change v⁻¹ • x = x
    have he : v • x = x := DiagramExp.stabilizes_neg D.upper x D.domain
    exact (congrArg (fun y => v⁻¹ • y) he.symm).trans (inv_smul_smul v x)
  · intro σ
    change σ • (D.upper.exp (-x))⁻¹ = (D.upper.exp (-x))⁻¹
    rw [smul_inv', D.upper.galois σ _ D.domain]
    have hx : lieKernelMapLinear M.group σ.toAlgHom x = x := (extend Ω M.group X).property σ
    change (D.upper.exp (lieKernelMapLinear M.group σ.toAlgHom (-x)))⁻¹ = _
    rw [map_neg, hx]
  · change D.E.exp Y = π v⁻¹ * _
    rw [map_inv, ← hk.2]
    exact DiagramExp.factorization D.E _ _ D.initial_domain hk.1 hv

/-- Conjugation of the covering component alone gives every rational
    representative, with the same residual factor and the same transporter. -/
theorem point (t : J y) :
    ∃ g : Transporter (Points Ω M.group) (extend Ω M.group X),
      (extend Ω M.group (D.projection.pr (D.x t))).val = g.val • (extend Ω M.group X).val ∧
      pointExtend F Ω G (D.u t) =
        fromCover (B := B) i (g.val * D.split.b.val * g.val⁻¹) * D.split.shift := by
  obtain ⟨g, hg, hx⟩ := D.projection.exists_transporter i (D.x t) (D.reps.mem t)
  refine ⟨g, hg, ((D.E.graph _ _).mp (D.image t)).2.symm.trans ?_⟩
  change leviLieTransport Ω i (D.x t) = fromCover (B := B) i g.val • initial (B := B) i at hx
  rw [hx, D.E.conjugate _ _ D.initial_domain, D.split.base, map_mul,
    map_mul, map_inv, ← mul_assoc, mul_assoc (fromCover (B := B) i g.val * _),
    (D.split.commute g.val).inv_right.eq, ← mul_assoc]

end ExponentialRow
end Langlands.Endoscopy.Weighted.ShiftedClass
