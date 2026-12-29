import Langlands.Endoscopy.Weighted.PinnedFrameRefinement
import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof
import Langlands.GroupScheme.IntegralModel.MaximalTorusDimension
import Langlands.Ngo.LieRegularProof

/-! # Rational Lie representatives on surviving twists -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedToriProof DescentLeviTransportProof HyperspecialMatching
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace DiagramFrameOrbit
open Langlands.Ngo QuasiSplitRegularLieOrbitProof
open scoped Langlands.GroupScheme.Lie.FieldLie

/-- The kernel of the adjoint Lie map has the dimension of a maximal torus
when that torus represents the full stabilizer. -/
theorem regular_open {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (hp : GoodCharacteristic k p.base)
    (X : Additive (lieKernel G k)) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i)
    (hx : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i) :
    Set.range (Lie.vectorPoints G k X).left ⊆ lieRegular p (Lie.adjointAction G) := by
  have := p.isConnectedReductive.smooth
  have := p.isSplitTorus.isAffineHom
  have := hi.2.1.isAffineHom
  have : Mono i.hom.hom := hx.1
  have : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  let b := Lie.adjointAction G
  have hb : Lie.RepresentsAdjoint G b := Lie.adjointAction_act_vectorPoints G
  have hlb := rank_le_stabilizerDimension_of_dominance p b hb (Chevalley.dominance p hp)
  have he : LinearMap.ker (LieAlgebra.ad k _ X) ≤ Lie.elementCentralizerLie G X.toMul := by
    intro Y hY
    let c := Lie.finiteCoordinates G
    apply (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mpr
    have hz : ⁅X, Y⁆ = 0 := LinearMap.mem_ker.mp hY
    have hbr := Lie.adjointDifferentialLieHom_apply_bracket c X Y
    rw [hz, map_zero] at hbr
    exact hbr
  rw [Lie.elementCentralizerLie, SubgroupFunctor.lie_eq_range _ k i hx] at he
  have hd := Submodule.finrank_mono he
  rw [LinearMap.finrank_range_of_inj (Lie.targetMapLinear_injective i k)] at hd
  rintro _ ⟨s, rfl⟩
  apply mem_lieRegular_of_ker_ad p b hb hlb X _ s
  rw [p.isSplitTorus.finrank_characterLattice_eq_lieDimension,
    p.isMaximalTorus.lieDimension_eq hi p.isConnectedReductive]
  exact hd

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "G₁" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- The vector need not lie in the Lie algebra of a specified rational
maximal torus. Its geometric stabilizer suffices for Kostant descent. -/
theorem rational [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType G.X.hom]
    (hG : IsQuasiSplit G) (Z : Additive (lieKernel G K))
    (hZ : ∀ σ : K ≃ₐ[F] K, ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G σ.toAlgHom Z) = Z)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {i : T.toGrp ⟶ G₁}
    (hi : IsMaximalTorus i)
    (hx : (Lie.elementCentralizer (G₁) ((Lie.kernelBaseChangeEquiv F K G K).symm Z.toMul)).IsRepresentedBy i) :
    ∃ (u : Space G) (g : Lie.AffinePoints G K),
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) u) = Z := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsAffineHom (G₁).X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))
  obtain ⟨D⟩ := quasiSplitClosurePinning F K G hG
  let p := D.pinning
  have hp : GoodCharacteristic K p.base := Or.inl ringChar.eq_zero
  obtain ⟨e, he, -⟩ := chevalleyRestriction K (G₁) p hp
  have hc : IsCharacteristicMap p (characteristicMapOf p e) := ⟨e, he, rfl⟩
  obtain ⟨ε, hε, -⟩ := kostantSection K (G₁) p hp _ hc
  let X := (Lie.kernelBaseChangeLinearEquiv F K G K).symm Z
  obtain ⟨Y, hY, g, hg⟩ := slice_conjugate p hp (Lie.adjointAction_act_vectorPoints (G₁))
    hc hε X (regular_open p hp X hi hx)
  have hg' : adjoint G K (Lie.affineBaseChangeEquiv F K G K g)
      (Lie.kernelBaseChangeLinearEquiv F K G K Y) = Z := by
    rw [← Lie.kernelBaseChangeLinearEquiv_adjoint, hg]
    exact LinearEquiv.apply_symm_apply _ _
  obtain ⟨u, hu⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K G
    ⟨_, fun σ => slice_fixed galoisKostantSlice D hp hc hε hY hg' σ (hZ σ)⟩
  refine ⟨u, Lie.affineBaseChangeEquiv F K G K g, ?_⟩
  exact (congrArg (adjoint G K (Lie.affineBaseChangeEquiv F K G K g))
    (show lieKernelMapLinear G (Algebra.ofId F K) u = Lie.kernelBaseChangeLinearEquiv F K G K Y from hu)).trans hg'

end DiagramFrameOrbit

open DiagramToralTransportProof
namespace DiagramFrame.Logarithm.Parameter
attribute [local instance] diagramTopology affineG affineW affineS affineU
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} (A : L.Parameter O δ)
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "T₀" => A.residual.twist
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
variable (R : A.residual.twist.Rebase y)
local notation "D₁" => R.twist.D

/-- The central part of the defect has trivial adjoint action. Its neutral
part gives a conjugator inside the rebased group. -/
theorem vector_stable (σ : Γ) : letI := R.red.isAffineHom
    ∃ g : Lie.AffinePoints (D₁) Ω,
      adjoint (D₁) Ω g (lieKernelMapLinear (D₁) σ.toAlgHom (A.vectorAt R)) = A.vectorAt R := by
  have := R.red.isAffineHom
  have : Mono R.twist.i.hom.hom := R.closed.mono_overHom
  let C := twistCenter (B.ad (T₀).base).toMonoidHom
  have hc : C ≤ Subgroup.center _ := inf_le_left
  obtain ⟨z, hz, n, hn, he⟩ :=
    (DiagramTorusComponents.mem_sup_of_le_center (W := (T₀).N) hc).mp (R.mem.2 σ)
  have hmem : y * n * y⁻¹ ∈ R.twist.N := by rw [R.neutral]; exact ⟨n, hn, rfl⟩
  obtain ⟨g, hg⟩ := hmem
  refine ⟨g, Lie.targetMapLinear_injective R.twist.i Ω ?_⟩
  change Lie.targetMapLinear R.twist.i Ω (g • (σ • A.vectorAt R)) = _
  rw [target_adjoint, ← target_galois, hg, A.image, smul_distrib_smul σ y L.Z₀, A.fixed]
  have hσ : σ • y = y * (z * n)⁻¹ := by rw [he]; group
  rw [← mul_smul, hσ, show y * n * y⁻¹ * (y * (z * n)⁻¹) = y * z⁻¹ by group,
    mul_smul, center_smul D.redG (Subgroup.inv_mem _ (hc hz))]

/-- Identify the geometric stabilizer before choosing a rational point. -/
theorem geometric_torus : ∃ (T : CommGroupScheme (Spec (CommRingCat.of Ω)))
    (i : T.toGrp ⟶ (𝔹).obj (D₁)), IsMaximalTorus i ∧
    (Lie.elementCentralizer ((𝔹).obj (D₁))
      ((Lie.kernelBaseChangeEquiv F Ω (D₁) Ω).symm (A.vectorAt R).toMul)).IsRepresentedBy i := by
  have := A.residual.red.smooth
  have := A.residual.red.isAffineHom
  have := R.red.smooth
  have := R.red.isAffineHom
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have hh := DiagramUnramifiedParameterProof.isClosedSubgroup_of_isConnectedFixed
    (T₀).α (T₀).pos (T₀).power (T₀).neutral
  obtain ⟨T, i, hi, ht⟩ := DiagramFrameOrbit.regular (K := Ω) hh hh A.residual.maximal
    A.initial L.Z₀ 1 (by ext u; rw [geometricTwist_mem_map_conj_iff, inv_one, one_mul, mul_one])
    (by rw [A.residual.square]; exact A.stabilizer) (by rw [one_smul, A.initial_image])
  have : Smooth (baseChanged F Ω (T₀).D).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd (T₀).D.X.hom (algebraBaseMap F Ω)))
  have : Smooth (baseChanged F Ω (D₁)).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd (D₁).X.hom (algebraBaseMap F Ω)))
  obtain ⟨q, hq, -⟩ := existsUnique_iso_of_range_eq
    ((hh.baseChange (algebraBaseMap F Ω)).comp_iso
      ((baseChanged F Ω D.G).innerIso ((baseChangeCoeffEquiv F Ω D.G).symm y)))
    (R.closed.baseChange (algebraBaseMap F Ω)) (conjugate_range _ _ y R.neutral)
  let X := Lie.kernelFieldExtension (K := Ω) (T₀).D A.initial.toMul
  have hX : Lie.kernelBaseChangeEquiv F Ω (T₀).D Ω X =
      lieKernelMap (T₀).D (Algebra.ofId F Ω) A.initial.toMul := MulEquiv.apply_symm_apply _ _
  have hqX : (Lie.kernelBaseChangeEquiv F Ω (D₁) Ω).symm (A.vectorAt R).toMul =
      Lie.targetMap q.hom Ω X := by
    apply (MulEquiv.symm_apply_eq _).mpr
    apply Additive.ofMul.injective
    have : Mono R.twist.i.hom.hom := R.closed.mono_overHom
    apply Lie.targetMapLinear_injective R.twist.i Ω
    rw [DiagramFrameOrbit.differential _ _ y q.hom hq, hX]
    exact (A.image R).trans (congrArg (y • ·) ((A.initial_image).symm.trans (transport_eq _ _)))
  refine ⟨(CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T, (𝔹).map i ≫ q.hom,
    ((maximalTorusBaseChange F Ω (T₀).D T i hi.1 hi.2.1).mp hi).comp_iso q, ?_⟩
  rw [hqX, ← Lie.elementCentralizer_comap_iso q.symm, Iso.symm_hom, ← targetMap_comp,
    Iso.hom_inv_id, DiagramUnramifiedSplittingProof.targetMap_id, Lie.elementCentralizer_fieldBaseChange]
  exact (ht.baseChange (algebraBaseMap F Ω)).comp_iso q

theorem orbit_nonempty (hq : IsQuasiSplit (D₁)) : (A.orbitAt R).Nonempty := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have : IsAlgClosure F Ω := ⟨IsSepClosed.isAlgClosed_of_perfectField Ω, inferInstance⟩
  obtain ⟨_, _, hi, hx⟩ := A.geometric_torus R
  obtain ⟨u, g, hg⟩ := DiagramFrameOrbit.rational hq (A.vectorAt R) (A.vector_stable R) hi hx
  exact ⟨u, g, hg⟩

end DiagramFrame.Logarithm.Parameter

universe a b d e m v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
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
theorem quasiSplit : IsQuasiSplit S.source.twist.D :=
  (S.model i).source.isQuasiSplit_of_reductive_model S.source.red
    ((S.model i).first.1.isConnectedReductive_algebraMap 𝓀[F])

/-- A base point for the torus placement and class bijections at a survivor. -/
def member : A.orbitAt S.source := Classical.choice (A.orbit_nonempty S.source S.quasiSplit).to_subtype

end DiagramFrame.Logarithm.Parameter.Family.Common
end Langlands.Endoscopy.Weighted
