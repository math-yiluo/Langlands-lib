import Langlands.Ngo.LieOrbital
import Langlands.Ngo.Nonstandard.PicardPresentation

/-! # The local Picard mass for the stable Lie integral -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard

open Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u w t l

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The geometric and integral data for one stable Lie integral, before
choosing a measure on the stabilizer or a Picard model. -/
structure ReductiveLieOrbit (J : CommGroupScheme (Spec (CommRingCat.of k))) where
  G : GroupScheme (Spec (CommRingCat.of k))
  reductive : IsConnectedReductive G
  model : IntegralModel ↥𝒪[k] k G
  integralLie : RelativeVector model.group
  lie : RelativeVector G
  point : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ lie.X
  centralizer : (J.toGrp : GroupScheme (Spec (CommRingCat.of k))) ≅ fibreGroup lie.adjointAction point
  L : Type u
  [fieldL : Field L]
  [algebraL : Algebra k L]
  [galoisL : IsGalois k L]
  [closedL : IsSepClosed L]
  [topL : TopologicalSpace L]
  [ringL : IsTopologicalRing L]
  [t2L : T2Space L]
  inducing : IsInducing (algebraMap k L)
  finite :
    letI := galoisOnSections L lie.X
    letI := actionOnSections L lie.adjointAction
    Finite (RationalClasses (G.affinePoints (CommAlgCat.of k L)) (fixedSection L point))

namespace ReductiveLieOrbit

attribute [local instance] fieldL algebraL galoisL topL ringL t2L RelativeVector.affine

variable {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] (d : ReductiveLieOrbit J)

local notation "R" => rationalPoints J.toGrp
local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "X" => (cover k d.L ⟶ d.lie.X)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "F" => (fixedGroup Γ B)
local notation "x" => (fixedSection d.L d.point)

local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
local instance : TopologicalSpace R := rationalPointTopology k J.X
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩
local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp
local instance : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
local instance : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
local instance : T2Space B := d.G.affinePointsT2Space _
local instance : MeasurableSpace F := borel _
local instance : BorelSpace F := ⟨rfl⟩
local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
local instance : Finite (RationalClasses B x) := d.finite
local instance : (lieGroupHaar d.model d.L d.inducing).IsMulRightInvariant :=
  lieGroupHaar_right d.model d.L d.inducing d.reductive

variable (dt : pointMeasure J) [dt.IsHaarMeasure]

/-- The stable Lie orbital integral with the given stabilizer measure. -/
def orbital : ℂ :=
  stableLieIntegral d.model d.integralLie d.lie d.L d.inducing d.point d.centralizer dt

/-- Rational stabilizer coordinates for the base point. -/
def coords : R ≃ₜ* stabilizer F (x).val :=
  fixedStabilizerHomeomorph d.L d.lie.adjointAction d.point d.inducing d.centralizer

/-- The normalized family of measures used for the stable Lie integral. -/
def family : OrbitalFamily B x :=
  sectionFamily d.L d.lie.adjointAction d.point d.centralizer d.inducing
    (lieGroupHaar d.model d.L d.inducing) dt

set_option maxHeartbeats 1500000 in
theorem normalized :
    IsNormalized B x ((toIsotropy B x).comp d.coords.toMonoidHom)
      (lieGroupHaar d.model d.L d.inducing) dt (d.family dt) := by
  have he : sectionIsotropy d.L d.lie.adjointAction d.point d.centralizer =
      (toIsotropy B x).comp d.coords.toMonoidHom := by
    apply MonoidHom.ext
    intro p
    exact Subtype.ext
      (coefficientStabilizerEquiv_extend d.L d.lie.adjointAction d.point d.centralizer d.inducing p)
  rw [← he]
  exact sectionFamily_isNormalized d.L d.lie.adjointAction d.point d.centralizer d.inducing
    (lieGroupHaar d.model d.L d.inducing) dt

variable (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp)

set_option maxHeartbeats 1800000 in
/-- Comparison with a Frobenius action and the affine Springer locus.
The geometric data are independent of the measure on the stabilizer. -/
structure PicardData where
  Ω : Type u
  [fieldΩ : Field Ω]
  [valuationΩ : ValuativeRel Ω]
  [algebraΩ : Algebra k Ω]
  [extensionΩ : ValuativeExtension k Ω]
  ρ : Ω ≃ₐ[k] Ω
  hρ : ∀ z : Ω, ρ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω) ↔ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω)
  H : Type w
  [groupH : Group H]
  σ : H ≃* H
  Y : Type t
  [actionY : MulAction H Y]
  θ : Y ≃ Y
  compatY : ∀ g y, θ (g • y) = σ g • θ y
  [topQ : TopologicalSpace (rational σ)]
  [groupTopQ : IsTopologicalGroup (rational σ)]
  [measQ : MeasurableSpace (rational σ)]
  [borelQ : BorelSpace (rational σ)]
  E : F ≃ₜ* rational σ
  f : fixedPoints Γ X ≃ {y : Y // θ y = y}
  equivariant : ∀ a : F, ∀ p q : fixedPoints Γ X,
    a • p.val = q.val ↔ E a • (f p).val = (f q).val
  orbit_iff : ∀ p : fixedPoints Γ X, p.val ∈ orbit B (x).val ↔ (f p).val ∈ orbit H (f x).val
  U : Subgroup H
  V : Set Y
  stableU : ∀ g ∈ U, σ g ∈ U
  langU : ∀ g ∈ U, ∃ a ∈ U, g * σ a = a
  stableV : ∀ g ∈ U, ∀ z ∈ V, g • z ∈ V
  integral_iff : ∀ a, E a ∈ integral σ U ↔ a ∈ lieIntegralSubgroup d.model d.L d.inducing
  test_iff : ∀ p : fixedPoints Γ X, (f p).val ∈ V ↔ p.val ∈ lieUnitSet d.model d.integralLie d.lie d.L
  c : rationalPoints (baseChanged k Ω J.toGrp) ≃* stabilizer H (f x).val
  conjugate : ∀ a, (c (rationalConjugate k Ω J.toGrp ρ a)).val = σ (c a).val
  langJ : ∀ a ∈ (𝓙.baseChangeValued Ω).integralPoints,
    ∃ b ∈ (𝓙.baseChangeValued Ω).integralPoints, a * rationalConjugate k Ω J.toGrp ρ b = b
  M : Type l
  [actionM : MulAction (PicardPoints 𝓙 Ω) M]
  τ : M ≃ M
  compatM : ∀ a m, τ (a • m) = picardAut 𝓙 Ω ρ hρ a • τ m
  [skeleton : Finite (Skeleton (TwistedGroupoid (picardAut 𝓙 Ω ρ hρ) τ compatM))]
  D : M ≃ ↥(locus U (f x).val V)
  twistD : ∀ m, (D (τ m)).val = TwistedCoset.twist σ U stableU 1 (D m).val
  actionD : ∀ a m, (D (picardClass 𝓙 Ω a • m)).val = (c a).val • (D m).val
  extension : ∀ a, (c (rationalExtend k Ω J.toGrp a)).val = (E (d.coords a).val).val
  transport : ∀ (b : Transporter B x) (g : H), g • (f x).val = (f ⟨b.val • (x).val, b.property⟩).val →
    ∀ (a : stabilizer (rational σ) (f x).val) (z : F),
      z.val = b.val * (E.symm a.val).val * b.val⁻¹ → (E z).val = g * a.val.val * g⁻¹

namespace PicardData

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ groupH actionY
  topQ groupTopQ measQ borelQ actionM skeleton

variable {d 𝓙} (P : PicardData d 𝓙)

/-- Recover the inclusion into geometric isotropy from equivariance. -/
def inclusion : stabilizer (rational P.σ) (P.f x).val →* isotropy B x where
  toFun a := ⟨(P.E.symm a.val).val, by
    apply (P.equivariant (P.E.symm a.val) x x).mpr
    rw [P.E.apply_symm_apply]
    exact a.property⟩
  map_one' := Subtype.ext (congrArg (fun z : F => z.val) P.E.symm.map_one)
  map_mul' a b := Subtype.ext (congrArg (fun z : F => z.val) (P.E.symm.map_mul a.val b.val))

set_option maxHeartbeats 2500000 in
/-- Use the actual adjoint orbit, its model-normalized group measure and the
family supplied by the scheme stabilizer. -/
def presentation : PicardPresentation.{u,u,w,t,u,u,l} 𝓙 dt where
  Ω := P.Ω
  ρ := P.ρ
  hρ := P.hρ
  «Γ» := Γ
  «B» := B
  «X» := X
  «x» := x
  locallyConstant := GaloisPoint.conjugate_isLocallyConstant k d.L d.G
  A := d.family dt
  G := P.H
  σ := P.σ
  Y := P.Y
  θ := P.θ
  compatY := P.compatY
  E := P.E
  f := P.f
  equivariant := P.equivariant
  orbit_iff := P.orbit_iff
  K := (lieIntegralSubgroup d.model d.L d.inducing).toSubgroup
  L := P.U
  U := lieUnitSet d.model d.integralLie d.lie d.L
  V := P.V
  stableL := P.stableU
  langL := P.langU
  stableV := P.stableV
  integral_iff := P.integral_iff
  test_iff := P.test_iff
  c := P.c
  conjugate := P.conjugate
  langJ := P.langJ
  M := P.M
  τ := P.τ
  compatM := P.compatM
  D := P.D
  twistD := P.twistD
  actionD := P.actionD
  e := d.coords
  extension := P.extension
  κ := P.inclusion
  isotropy_eq := fun _ => rfl
  transport := P.transport
  dg := lieGroupHaar d.model d.L d.inducing
  openK := (lieIntegralSubgroup d.model d.L d.inducing).isOpen
  compactK := lieIntegralSubgroup_compact d.model d.L d.inducing
  volumeK := lieGroupHaar_self d.model d.L d.inducing
  normalized := d.normalized dt

theorem orbital_eq : (P.presentation dt).orbital = d.orbital dt := rfl

local notation "C" => TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM

set_option maxHeartbeats 1600000 in
/-- Finiteness of the actual twisted quotient under the Picard comparison hypotheses. -/
theorem finite : GroupoidCardinality.IsFinite C := by
  let := rationalPoint_locallyCompactSpace k J.toGrp
  exact (P.presentation Measure.haar).mass.choose

/-- The groupoid cardinality is defined before choosing the Haar measure to compare. -/
def count : ℂ := stableCard P.finite

set_option maxHeartbeats 1600000 in
theorem count_eq : P.count = (dt.real (𝓙.integralPoints : Set R) : ℂ) * d.orbital dt :=
  (P.presentation dt).count_eq

theorem count_eq_of_volume_one (h : dt (𝓙.integralPoints : Set R) = 1) :
    P.count = d.orbital dt := by
  rw [P.count_eq dt, measureReal_def, h, ENNReal.toReal_one, Complex.ofReal_one, one_mul]

theorem orbital_eq_div :
    d.orbital dt = P.count / (dt.real (𝓙.integralPoints : Set R) : ℂ) := by
  have hpos := ENNReal.toReal_pos
    ((integralOpen 𝓙).isOpen.measure_pos dt ⟨1, (integralOpen 𝓙).one_mem⟩).ne'
    (show dt (integralOpen 𝓙 : Set R) < ⊤ from (integralOpen_compact 𝓙).measure_lt_top).ne
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr
  rw [P.count_eq dt, mul_comm]
  rfl

/-- A change of Picard model only changes the mass by the volume factor. -/
theorem change_model {𝓘 : IntegralModel ↥𝒪[k] k J.toGrp} (P' : PicardData d 𝓘) :
    (dt.real (𝓘.integralPoints : Set R) : ℂ) * P.count =
      (dt.real (𝓙.integralPoints : Set R) : ℂ) * P'.count := by
  rw [P.count_eq dt, P'.count_eq dt, mul_left_comm]

variable {J' : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J'.X.left]
  [LocallyOfFiniteType J'.X.hom] {d' : ReductiveLieOrbit J'} {𝓙' : IntegralModel ↥𝒪[k] k J'.toGrp}
  (Q : PicardData d' 𝓙')

local instance : T2Space R := rationalPoint_t2Space k J.toGrp
local instance : TopologicalSpace (rationalPoints J'.toGrp) := rationalPointTopology k J'.X
local instance : MeasurableSpace (rationalPoints J'.toGrp) := borel _
local instance : IsTopologicalGroup (rationalPoints J'.toGrp) := rationalPoint_isTopologicalGroup k J'.toGrp
local instance : T2Space (rationalPoints J'.toGrp) := rationalPoint_t2Space k J'.toGrp
local instance : BorelSpace (rationalPoints J'.toGrp) := ⟨rfl⟩
variable (du : pointMeasure J') [du.IsHaarMeasure]

/-- The index relation for the two twisted groupoids is equivalent to the
stable Lie integral identity when the measures match along the centralizer map. -/
theorem balanced_iff (p : J ⟶ J')
    (hp : MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) dt du) :
    BalancedPicardCount 𝓙 𝓙' p P.count Q.count ↔ d.orbital dt = d'.orbital du :=
  haarCount _ (integralOpen 𝓙) (integralOpen 𝓙') dt du (integralOpen_compact 𝓙)
    (integralOpen_compact 𝓙') hp P.count Q.count (d.orbital dt) (d'.orbital du)
    (P.count_eq dt) (Q.count_eq du)

end PicardData
end ReductiveLieOrbit
end Langlands.Ngo.Nonstandard
