import Langlands.Endoscopy.Weighted.DiagramIntegralWeylProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedToriProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Endoscopy.Weighted.LeviArithmeticCalibration

/-! # Integral representatives of the geometric reference frame -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open Principal groupCohomology
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

namespace WeylCup.WordPair.IntegralChart
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- A geometric subgroup arising from a maximal torus with a reductive
model mapping to the given model of the ambient group. -/
def ExtendsTorus {H : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F H) (U : Subgroup (H.affinePoints 𝔸)) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H)
    (N : IntegralModel ↥𝒪[F] F T.toGrp), IsMaximalTorus t ∧ IsReductive N.group ∧
      Nonempty (N.Hom M t) ∧ (affinePointsTarget T.toGrp t 𝔸).range = U

open DiagramIntegralWeylProof in
/-- An integral transporter of the prescribed geometric action differs
from the original transporter by left multiplication in the target torus. -/
theorem exists_translate {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (M : IntegralModel ↥𝒪[F] F H) (hM : IsReductive M.group)
    (x : H.affinePoints 𝔸) {U V : Subgroup (H.affinePoints 𝔸)}
    (hU : ExtendsTorus M U) (hV : ExtendsTorus M V)
    (hx : U.map (MulAut.conj x).toMonoidHom = V) :
    ∃ v ∈ V, v * x ∈ unramifiedUnit M := by
  obtain ⟨T,t,N,ht,hN,hn,rfl⟩ := hU
  obtain ⟨S,s,P,hs,hP,hp,rfl⟩ := hV
  obtain ⟨D,C,d,π,hc⟩ := simplyConnectedDerivedCoverExistence F H hH
  obtain ⟨L,_,_,_,hL,htr⟩ := diagramIntegralTransport d π hc M hM
  obtain ⟨g,hg,he⟩ := (htr T S t s ht hs N P hN hn hP hp).2 x hx
  rw [hL] at hg
  let n := C.affinePointsTarget (π ≫ d) 𝔸 g
  have h₁ := hH.isAffineHom
  have h₂ := isSeparated_baseChanged (K := Ω) (G := H)
  have h₃ := smooth_baseChanged (K := Ω) ht.1
  have hy : x⁻¹ * n ∈ (affinePointsTarget T.toGrp t 𝔸).range := by
    apply mem_range_of_commute hH ht
    intro τ
    have e := he _ ⟨τ,rfl⟩
    calc
      _ = x⁻¹ * (n * affinePointsTarget T.toGrp t 𝔸 τ * n⁻¹) * x := by group
      _ = _ := by rw [e]; group
  refine ⟨n * x⁻¹,?_,?_⟩
  · rw [← hx]
    exact Subgroup.mem_map.mpr ⟨_,hy,by change x * (x⁻¹ * n) * x⁻¹ = _; group⟩
  · rw [inv_mul_cancel_right]
    exact hg.1

variable {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}
  {I M N : Type} [AddCommGroup M] [AddCommGroup N]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι₀ : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair.{0,0,0,0,0,0,0,0,0,0} W (SeparableClosure F)ˣ ι₀}
  {p : W →* Gal(SeparableClosure F/F)} {C : PeriodChart Q P.E χ} {b : Q.Base}
  (A : IntegralChart C b)

/-- Realize the geometric ambient group over the base field. The two
subgroups tested are the pinned torus and its inverse conjugate. -/
structure Model (p : W →* Gal(SeparableClosure F/F)) where
  H : GroupScheme (Spec (CommRingCat.of F))
  red : IsConnectedReductive H
  level : IntegralModel ↥𝒪[F] F H
  good : IsReductive level.group
  e : P.geom.J ≃* H.affinePoints 𝔸
  action : ∀ i g, e (P.geom.σ i • g) = p i • e g
  integral : ∀ g, P.geom.π g ∈ A.K ↔ level.HasIntegralCoordinates Ω (e g)
  pinned : ExtendsTorus level (e.toMonoidHom.comp P.geom.j).range
  source : ExtendsTorus level ((e.toMonoidHom.comp P.geom.j).range.map
    (MulAut.conj (e P.geom.g)⁻¹).toMonoidHom)

namespace Model
variable {A} (B : A.Model p)

theorem exists_unit : ∃ a, B.e (P.geom.j a * P.geom.g) ∈ unramifiedUnit B.level := by
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_translate B.red B.level B.good (B.e P.geom.g)
    B.source B.pinned (by
      rw [Subgroup.map_map]
      have h : (MulAut.conj (B.e P.geom.g)).toMonoidHom.comp
          (MulAut.conj (B.e P.geom.g)⁻¹).toMonoidHom = MonoidHom.id _ := by
        apply MonoidHom.ext
        intro t
        change B.e P.geom.g * ((B.e P.geom.g)⁻¹ * t * ((B.e P.geom.g)⁻¹)⁻¹) * (B.e P.geom.g)⁻¹ = t
        group
      rw [h, Subgroup.map_id])
  exact ⟨a,by rw [map_mul]; exact ha⟩

omit [CharZero F] in
include B in
theorem frobenius (i : W) (g : P.geom.J) (hg : P.geom.π g ∈ A.K) :
    P.geom.π (P.geom.σ i • g) ∈ A.K := by
  rw [B.integral,B.action]
  intro a
  change IsIntegral _ (B.H.affinePointEvaluation _
    (B.H.affinePointMap (CommAlgCat.ofHom (p i).toAlgHom) (B.e g)) _)
  rw [B.H.affinePointEvaluation_map (CommAlgCat.ofHom (p i).toAlgHom) (B.e g)
    (B.level.genericCoordinate a)]
  exact ((B.integral g).mp hg a).map ((p i).toAlgHom.restrictScalars ↥𝒪[F])

include B in
theorem exists_lift (d : IsWeilProjection p)
    (hr : ∀ a, P.X.regular (P.x * P.X.boundary a).1) : Nonempty (A.Lift d) := by
  obtain ⟨a,ha⟩ := B.exists_unit
  have := B.red.isAffineHom
  refine ⟨⟨a,hr a,(B.integral _).mpr ?_,B.frobenius d.φ,?_⟩⟩
  · exact ((UnramifiedUnitLangProof.mem_unramifiedUnit_iff B.level _).mp ha).1
  · intro i hi
    apply B.e.injective
    rw [B.action]
    obtain ⟨g,rfl⟩ := (d.range i).mp hi
    rw [d.projected]
    obtain ⟨τ,rfl⟩ := (IsWeilProjection.overFixed F).surjective g
    rw [IsWeilProjection.restrict]
    exact DiagramUnramifiedToriProof.inertia_smul_eq_of_mem_unramifiedUnit B.level τ ha

end Model
end WeylCup.WordPair.IntegralChart

namespace CoveringLevi.MatchedPinning.ArithmeticPinning
open WeylCup AbsoluteTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  {E : MatchedPinning R} [MulDistribMulAction E.W (SeparableClosure F)ˣ]
  (D : E.ArithmeticPinning)
attribute [local instance] ArithmeticPinning.grp ArithmeticPinning.gM ArithmeticPinning.gN
  ArithmeticPinning.gM' ArithmeticPinning.gN' ArithmeticPinning.gA ArithmeticPinning.gB
  ArithmeticPinning.gF ArithmeticPinning.coeff

/-- Construct the integral reference using the model of the two tori,
without choosing a translate of the given geometric transporter. -/
def IntegralReference.ofModel (l : D.Lengths) (c : PhaseCoordinates D.w₂)
    (hc : D.tori.χ₀ c.period = MonoidHom.id (SeparableClosure F)ˣ)
    (A : WordPair.IntegralChart D.periods R.D.base) (B : A.Model D.p)
    (dual : WordPair.DualInertia D.weil D.periods R.D.base)
    (weights : D.periods.dual.Weights R.D.base) : D.IntegralReference :=
  ⟨l,c,hc,A,(B.exists_lift D.weil (fun _ => trivial)).some,dual,weights⟩

end CoveringLevi.MatchedPinning.ArithmeticPinning
end Langlands.Endoscopy.Weighted
