import Langlands.Endoscopy.Weighted.DiagramFrameClasses
import Langlands.Endoscopy.Weighted.DiagramFrameLieComparison

/-! # Matching pairs from the actual representatives in the smaller Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family.Common
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open HyperspecialMatching DescentLeviTransportProof LeviCoverIndexProof
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local instance] diagramTopology affineG

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Q : DiagramFrame D}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {M : DiagramLeviModel C} {j : P.L.rows.regular}
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} {V : A.Family} {U : V.Row M j} {i : V.Good}
  (S : Common U i) (J : V.Restriction i.val S.source) (k : V.Good)

local notation "Ω" => SeparableClosure F
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "T₀" => A.residual.twist
local notation "𝔤" => Additive (lieKernel D.G Ω)
local notation "D₁" => S.source.twist.D
local notation "f₁" => S.source.twist.i
local notation "Wₖ" => S.model k
attribute [local instance] affSource affTarget

/-- Include the smaller Levi in the integral neutral group at the given twist. -/
def lowerMap : J.H ⟶ D.G := J.f ≫ (Wₖ).q.hom ≫ (Wₖ).j

theorem lowerMap_injective : Function.Injective (rationalPoints.map (S.lowerMap J k)) := by
  have := J.centralizer.1
  have := S.source.closed.mono_overHom
  intro a b h
  unfold lowerMap at h
  rw [(Wₖ).square] at h
  simp only [rationalPoints.map_comp_apply] at h
  have h₁ := (rationalPoints.mapEquiv (Wₖ).c).injective h
  have h₂ : rationalPoints.map J.f a = rationalPoints.map J.f b :=
    (cancel_mono (f₁).hom.hom).mp h₁
  exact (cancel_mono J.f.hom.hom).mp h₂

def lowerVector (q : J.Classes) : 𝔤 := leviLieTransport Ω (S.lowerMap J k) (J.point q)

/-- The differential along this inclusion is the same as the corrected
transport from the reference survivor. -/
theorem lowerVector_eq (q : J.Classes) :
    S.lowerVector J k q = (S.transporter k).g •
      leviLieTransport Ω (f₁) (Lie.targetMapLinear J.f F (J.point q)) := by
  have h := (Wₖ).compare_lie D.redG (Lie.targetMapLinear J.f F (J.point q))
  unfold lowerVector lowerMap leviLieTransport
  rw [Lie.targetMapLinear_comp, Lie.targetMapLinear_comp]
  exact h

private theorem lower_reps :
    let W := transportedClass Γ (lieOrbit (T₀).N L.Z₀) (V.t k.val)
    let N := V.neutral k.val
    Function.Injective (S.lowerVector J k) ∧ Set.range (S.lowerVector J k) ⊆ W ∧
      (∀ v ∈ W, ∃ q, ∃ a ∈ N, a • S.lowerVector J k q = v) ∧
      (∀ q q', ∀ a ∈ N, a • S.lowerVector J k q = S.lowerVector J k q' → q = q') := by
  have : Smooth D.G.X.hom := D.redG.smooth
  have : Mono (f₁).hom.hom := S.source.closed.mono_overHom
  let t := S.transporter k
  have hg := t.group_iff (rational_map D.redG).2
  have hc := t.class_iff (fun σ g (v : 𝔤) => smul_distrib_smul σ g v)
    (fun _ h v => center_smul D.redG h v) L.Z₀
  have he (a : D.G.affinePoints (CommAlgCat.of F Ω)) (v : 𝔤) :
      MulAut.conj t.g a • (t.g • v) = t.g • (a • v) := by
    rw [MulAut.conj_apply, mul_smul, inv_smul_smul, mul_smul]
  have sep (q q' : J.Classes) (a) (ha : a ∈ V.neutral k.val)
      (h : a • S.lowerVector J k q = S.lowerVector J k q') : q = q' := by
    obtain ⟨b, rfl⟩ := (MulAut.conj t.g).surjective a
    obtain ⟨g, rfl⟩ := (V.rational_iff i.val S.source b).mp ((hg b).mp ha)
    obtain ⟨r, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F (D₁)).surjective g
    rw [lowerVector_eq, lowerVector_eq, he, ← transport_adjoint (K := Ω) (f₁)] at h
    refine J.large.separates q q' ⟨r, ?_⟩
    exact Lie.targetMapLinear_injective (f₁) F
      (Lie.lieKernelMapLinear_base_injective F Ω D.G (MulAction.injective t.g h))
  refine ⟨fun q q' h => sep q q' 1 (Subgroup.one_mem _) ((one_smul _ _).trans h), ?_, ?_, sep⟩
  · rintro _ ⟨q, rfl⟩
    rw [lowerVector_eq]
    exact (hc _).mpr ((A.orbit_bijOn S.source).mapsTo (J.large.mem q))
  · intro v hv
    obtain ⟨w, rfl⟩ := MulAction.surjective t.g v
    obtain ⟨u, hu, rfl⟩ := (A.orbit_bijOn S.source).surjOn ((hc w).mp hv)
    obtain ⟨q, r, rfl⟩ := J.large.covers u hu
    let g := AffineWeil.sectionsCoeffEquiv F (D₁) r
    have ha := (V.rational_iff i.val S.source _).mpr ⟨g, rfl⟩
    refine ⟨q, _, (hg _).mpr ha, ?_⟩
    rw [lowerVector_eq, he, ← transport_adjoint (K := Ω) (f₁)]
    rfl

/-- Use identical smaller Levi representatives at all the surviving twists. -/
def lowerFamily : DiagramSurvivingFamily j U.levi A.E V.t S.z (S.lowerVector J) :=
  S.enumeration.commonFamily V.reps S.z (S.lowerVector J) (S.lower_reps J)

/-- Rational exponential factors for these exact representatives. -/
def lowerIntegral : IntegralTwistFamily R U.levi A.E L.Z₀ (S.lowerFamily J).classes := by
  refine IntegralTwistFamily.of_reps (A := (S.lowerFamily J).classes) U.chart A.domain A.neutral
    (fun b => V.t (S.z b).val) (fun b => S.lowerVector J (S.z b))
    (fun b => V.reps.mem _) (fun b => V.integral _ (S.z b).property) ?_
    (fun b => (S.lower_reps J (S.z b)).1) (S.lowerFamily J).groups
    (fun b q => (S.lowerFamily J).point ⟨b,q⟩)
  refine ⟨fun b => (S.lower_reps J (S.z b)).2.1, ?_, ?_⟩
  · intro b w hw
    obtain ⟨q, hq⟩ := (S.lower_reps J (S.z b)).2.2.1 w hw
    exact ⟨_, Set.mem_range_self q, hq⟩
  · rintro b _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ a ha h
    exact congrArg (S.lowerVector J (S.z b)) ((S.lower_reps J (S.z b)).2.2.2 q q' a ha h)

variable (b : Fin (Nat.card V.Good))

/-- The rational torsion point in the twisted Levi, independent of the Lie label. -/
def torsionLift : {η₁ : P.L.X // P.L.incl η₁ =
    U.levi.point (B.conj (V.t (S.z b).val)⁻¹ (T₀).base)} := by
  apply Classical.choice
  obtain ⟨_, ⟨u, _, rfl⟩, he⟩ := V.integral _ (S.z b).property
  refine ⟨⟨P.L.P.left (M.f u) M.origin, ?_⟩⟩
  have h₀ : (T₀).origin ∈ twistedCoset B (twistRationalMap F D.G).range
      (T₀).origin := ⟨1, Subgroup.one_mem _, B.one_left _⟩
  change B.left (twistRationalMap F D.G u) (T₀).origin =
    B.conj (V.t (S.z b).val)⁻¹ (T₀).base at he
  rw [C.coordinates.incl, M.ambient, ← he, U.levi.left _ _ h₀, U.levi.origin, U.chart.group]

abbrev lowerExp (q : J.Classes) : rationalPoints D.G := ((S.lowerIntegral J).row b q).u

theorem lower_image (q : J.Classes) :
    DiagramExpPair D.G (leviLieTransport Ω (S.lowerMap J (S.z b)) (J.point q))
      (pointExtend F Ω D.G (S.lowerExp J b q)) :=
  (A.E.graph _ _).mpr ⟨((S.lowerIntegral J).row b q).domain,
    ((S.lowerIntegral J).row b q).exp.symm⟩

theorem lower_lift (q : J.Classes) :
    P.L.incl (P.L.P.left (M.f (S.lowerExp J b q)) (S.torsionLift b).val) =
      (S.lowerFamily J).classes.ϕ ⟨b,q⟩ := by
  rw [C.coordinates.incl, (S.torsionLift b).property, ← U.chart.group]
  exact ((S.lowerIntegral J).ambient b q).2.factor.symm

end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter.Family.Common
