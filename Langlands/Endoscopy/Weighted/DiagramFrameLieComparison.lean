import Langlands.Endoscopy.Weighted.DiagramFrameRepresentatives

/-! # Integral comparison of Lie representatives in the neutral groups -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)

namespace DiagramIntegralTwist
variable {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {T : HyperspecialTwistData M B} {y : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  (W : DiagramIntegralTwist T y)

/-- Over the separable closure the automorphism of the original Levi
is conjugation by the corrected integral transporter. -/
theorem inner_over (hG : IsConnectedReductive G) :
    (𝔹).map W.c.hom = ((baseChanged F Ω G).innerIso ((baseChangeCoeffEquiv F Ω G).symm
      (y * W.d))).hom := by
  have hR : IsConnectedReductive ((𝔹).obj G) := hG.baseChange_fieldPoint (algebraBaseMap F Ω)
  have := hR.isAffineHom
  have := hR.smooth
  have : IsReduced ((𝔹).obj G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Ω _ ((𝔹).obj G).X.hom
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      Ω ((𝔹).obj G).X)
  intro x
  change rationalPoints.map ((𝔹).map W.c.hom) x = rationalPoints.map
    (((𝔹).obj G).innerIso ((baseChangeCoeffEquiv F Ω G).symm (y * W.d))).hom x
  apply (baseChangeCoeffEquiv F Ω G).injective
  rw [baseChangeCoeffEquiv_map, W.conjugates, rationalPoints_map_innerIso]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- The integral isomorphism of the neutral groups and the corrected
transporter induce the same action on Lie vectors in the original Levi. -/
theorem compare_lie (hG : IsConnectedReductive G) [IsAffineHom G.X.hom]
    [IsAffineHom T.D.X.hom] [IsAffineHom W.H.X.hom] (u : Space T.D) :
    leviLieTransport Ω W.j (Lie.targetMapLinear W.q.hom F u) =
      (y * W.d) • leviLieTransport Ω T.i u := by
  have hsq : (𝔹).map W.q.hom ≫ (𝔹).map W.j = (𝔹).map T.i ≫
      ((baseChanged F Ω G).innerIso ((baseChangeCoeffEquiv F Ω G).symm (y * W.d))).hom := by
    rw [← Functor.map_comp, W.square, Functor.map_comp, W.inner_over hG]
  rw [DescentLeviTransportProof.transport_eq, DescentLeviTransportProof.transport_eq,
    lieKernelMapLinear_targetMapLinear]
  obtain ⟨t, ht⟩ := (Lie.kernelBaseChangeEquiv F Ω T.D Ω).surjective
    (lieKernelMapLinear T.D (Algebra.ofId F Ω) u).toMul
  have he := DiagramFrameOrbit.differential T.i W.j (y * W.d) _ hsq t
  rw [Lie.kernelBaseChangeEquiv_target, ht] at he
  exact he

end DiagramIntegralTwist

namespace DiagramFrame.Logarithm.Parameter.Family.Common
attribute [local instance] diagramTopology affineG
variable {D : DiagramReference F} {Q : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X}
  {P : InducedRegular.{a,b,d,0,e,0} F} {H : Type m} [Group H] [TopologicalSpace H]
  {R : CompactOrigin P.R H} {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}
  {M : DiagramLeviModel C} {j : P.L.rows.regular}
  {I : DiagramJordan D (C.target (P.L.q j.val))} {L : Q.Logarithm I}
  {A : L.Parameter O δ} {V : A.Family} {U : V.Row M j}
  {i : V.Good} (S : Common U i) (k : V.Good)
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "T₀" => A.residual.twist
local notation "Wₖ" => S.model k
local notation "D₁" => S.source.twist.D

local instance affSource : IsAffineHom (D₁).X.hom := S.source.red.isAffineHom
local instance affTarget : IsAffineHom (Wₖ).H.X.hom :=
  (IsConnectedReductive.of_iso (Wₖ).q.symm S.source.red).isAffineHom

/-- The orbit transported by the isomorphism of the intersected models. -/
def targetOrbit : Set (Space (Wₖ).H) :=
  Lie.targetMapLinear (Wₖ).q.hom F '' A.orbitAt S.source

/-- Representatives in the target Lie algebra, indexed at the source. -/
def targetRep (u : V.S i.val) : Space (Wₖ).H :=
  Lie.targetMapLinear (Wₖ).q.hom F (V.representative i.val S.source u)

theorem targetRep_image (u : V.S i.val) :
    leviLieTransport Ω (Wₖ).j (S.targetRep k u) = S.vector k u := by
  rw [targetRep, DiagramIntegralTwist.compare_lie _ D.redG, V.representative_image]
  rfl

/-- The orbit defined using the comparison is intrinsic to the twist. -/
theorem targetOrbit_iff (u : Space (Wₖ).H) : u ∈ S.targetOrbit k ↔
    leviLieTransport Ω (Wₖ).j u ∈ transportedClass Γ (lieOrbit (T₀).N L.Z₀) (V.t k.val) := by
  have h (x : Space (D₁)) : leviLieTransport Ω (Wₖ).j (Lie.targetMapLinear (Wₖ).q.hom F x) ∈
      transportedClass Γ (lieOrbit (T₀).N L.Z₀) (V.t k.val) ↔
      leviLieTransport Ω S.source.twist.i x ∈
        transportedClass Γ (lieOrbit (T₀).N L.Z₀) (V.t i.val) := by
    rw [DiagramIntegralTwist.compare_lie _ D.redG]
    exact (S.transporter k).class_iff (fun σ g v => smul_distrib_smul σ g v)
      (fun _ hc v => HyperspecialMatching.center_smul D.redG hc v) _ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mpr ((A.orbit_bijOn S.source).mapsTo hx)
  · intro hu
    let x := Lie.targetMapLinear (Wₖ).q.inv F u
    have hx : Lie.targetMapLinear (Wₖ).q.hom F x = u := Lie.targetMapLinear_inv_hom (Wₖ).q F u
    rw [← hx, h] at hu
    obtain ⟨v, hv, he⟩ := (A.orbit_bijOn S.source).surjOn hu
    have : Smooth D.G.X.hom := D.redG.smooth
    have : Mono S.source.twist.i.hom.hom := S.source.closed.mono_overHom
    have he' : v = x := Lie.targetMapLinear_injective S.source.twist.i F
      (Lie.lieKernelMapLinear_base_injective F Ω D.G he)
    exact ⟨x, he' ▸ hv, hx⟩

theorem target_representatives : LieOrbitRepresentatives (rationalPoints (Wₖ).H)
    (S.targetOrbit k) (S.targetRep k) := by
  have := S.source.red.smooth
  have : IsAffine (D₁).X.left := isAffine_of_isAffineHom (D₁).X.hom
  have hr := V.representatives i.val S.source
  refine ⟨fun u => ⟨_, hr.mem u, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, g, hg⟩ := hr.covers x hx
    refine ⟨u, rationalPoints.map (Wₖ).q.hom g, ?_⟩
    exact (GeometricLie.target_smul (D₁) (Wₖ).q.hom g
      (V.representative i.val S.source u)).symm.trans (congrArg (Lie.targetMapLinear (Wₖ).q.hom F) hg)
  · rintro u v ⟨g, hg⟩
    obtain ⟨r, rfl⟩ := (rationalPoints.mapEquiv (Wₖ).q).surjective g
    apply hr.separates u v
    refine ⟨r, ?_⟩
    apply Function.LeftInverse.injective (Lie.targetMapLinear_hom_inv (Wₖ).q F)
    rw [GeometricLie.target_smul]
    exact hg

end DiagramFrame.Logarithm.Parameter.Family.Common
end Langlands.Endoscopy.Weighted
