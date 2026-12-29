import Langlands.Endoscopy.Weighted.DiagramFrameRepresentatives
import Langlands.Endoscopy.Weighted.RegularLieRepresentativesProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.AffineCartierSmoothProof

/-! # Full Lie centralizers in a transported diagram orbit -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedToriProof DescentLeviTransportProof
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

namespace DiagramFrameOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] [IsAffineHom J.X.hom]
  {h : H ⟶ M} {f : J ⟶ M} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {t : T.toGrp ⟶ H}
local notation "𝔸" => CommAlgCat.of F K
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- The stabilizer of the translated vector has exactly the translated
point image of the original torus. -/
theorem centralizer_range (hf : IsClosedSubgroup f) (x : Space J)
    {C : GroupScheme (Spec (CommRingCat.of F))} {c : C ⟶ J}
    (hc : (Lie.elementCentralizer J x.toMul).IsRepresentedBy c)
    (Z : Additive (lieKernel M K)) (v : M.affinePoints 𝔸)
    (hy : (J.affinePointsTarget f 𝔸).range =
      (H.affinePointsTarget h 𝔸).range.map (MulAut.conj v).toMonoidHom)
    (hz : MulAction.stabilizer (M.affinePoints 𝔸) Z ⊓ (H.affinePointsTarget h 𝔸).range =
      (affinePointsTarget T.toGrp (t ≫ h) 𝔸).range)
    (hx : leviLieTransport K f x = v • Z) :
    (C.affinePointsTarget (c ≫ f) 𝔸).range =
      (affinePointsTarget T.toGrp (t ≫ h) 𝔸).range.map (MulAut.conj v).toMonoidHom := by
  have : Mono f.hom.hom := hf.mono_overHom
  have hg (g : J.affinePoints 𝔸) : g ∈ (C.affinePointsTarget c 𝔸).range ↔
      v⁻¹ * J.affinePointsTarget f 𝔸 g * v ∈ MulAction.stabilizer (M.affinePoints 𝔸) Z := by
    change g ∈ (SubgroupFunctor.range c).carrier ((algSpec (CommRingCat.of F)).obj
      (op (CommAlgCat.of F K))) ↔ _
    rw [hc.2, Lie.mem_elementCentralizer_adjoint_iff, MulAction.mem_stabilizer_iff]
    change g • lieKernelMapLinear J (Algebra.ofId F K) x = lieKernelMapLinear J (Algebra.ofId F K) x ↔ _
    rw [← (Lie.targetMapLinear_injective f K).eq_iff, target_adjoint,
      ← transport_eq, hx, mul_smul, mul_smul, inv_smul_eq_iff]
  ext a
  rw [← hz, geometricTwist_mem_map_conj_iff, Subgroup.mem_inf,
    ← geometricTwist_mem_map_conj_iff (H := (H.affinePointsTarget h 𝔸).range), ← hy]
  constructor
  · rintro ⟨u, rfl⟩
    rw [DiagramGeometricClassProof.affinePointsTarget_comp]
    exact ⟨(hg _).mp ⟨u, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨ha, g, rfl⟩
    obtain ⟨u, rfl⟩ := (hg g).mpr ha
    exact ⟨u, DiagramGeometricClassProof.affinePointsTarget_comp c f u⟩

/-- Descend the full centralizer along the conjugation square, even if
neither the conjugator nor the transported torus map descends. -/
theorem regular [CharZero F] [IsAlgClosed K] [Smooth H.X.hom] [Smooth J.X.hom]
    (hh : IsClosedSubgroup h) (hf : IsClosedSubgroup f) (ht : IsMaximalTorus t)
    (x : Space J) (Z : Additive (lieKernel M K)) (v : M.affinePoints 𝔸)
    (hy : (J.affinePointsTarget f 𝔸).range =
      (H.affinePointsTarget h 𝔸).range.map (MulAut.conj v).toMonoidHom)
    (hz : MulAction.stabilizer (M.affinePoints 𝔸) Z ⊓ (H.affinePointsTarget h 𝔸).range =
      (affinePointsTarget T.toGrp (t ≫ h) 𝔸).range)
    (hx : leviLieTransport K f x = v • Z) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ J),
      IsMaximalTorus j ∧ (Lie.elementCentralizer J x.toMul).IsRepresentedBy j := by
  obtain ⟨C, c, hc, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable J x.toMul
  have hr := centralizer_range hf x hc Z v hy hz hx
  have : IsAffineHom H.X.hom := hh.isAffineHom
  have : Smooth C.X.hom := affineCartierSmooth F C hcl.isAffineHom hcl.locallyOfFiniteType
  have : Smooth T.toGrp.X.hom := ht.1.smooth
  have : Smooth (baseChanged F K H).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd H.X.hom (algebraBaseMap F K)))
  have : Smooth (baseChanged F K J).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd J.X.hom (algebraBaseMap F K)))
  have : Smooth (baseChanged F K C).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd C.X.hom (algebraBaseMap F K)))
  have : Smooth (baseChanged F K T.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd T.toGrp.X.hom (algebraBaseMap F K)))
  let b := algebraBaseMap F K
  let u := (baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm v)
  obtain ⟨q, hq, -⟩ := existsUnique_iso_of_range_eq ((hh.baseChange b).comp_iso u)
    (hf.baseChange b) (conjugate_range h f v hy)
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_range_eq (((ht.2.1.comp hh).baseChange b).comp_iso u)
    ((hcl.comp hf).baseChange b) (conjugate_range (t ≫ h) (c ≫ f) v hr)
  have he' : e.hom ≫ (𝔹).map c = (𝔹).map t ≫ q.hom := by
    have : Mono ((𝔹).map f).hom.hom := (hf.baseChange b).mono_overHom
    apply FixedLeviCentralizerProof.cancel_mono_hom ((𝔹).map f)
    rw [Functor.map_comp, Functor.map_comp, Category.assoc] at he
    rw [Category.assoc, Category.assoc, hq, he]
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  let D := CommGroupScheme.baseChange (algebraBaseMap F K)
  have hcomm : IsCommMonObj C.X := by
    apply isCommMonObj_of_baseChange (algebraBaseMap F K) C
    have : IsCommMonObj ((𝔹).obj T.toGrp).X := (D.obj T).comm
    apply (isCommMonObj_iff_isMulCommutative _).2
    intro U
    refine ⟨⟨fun a d => ?_⟩⟩
    apply (isoPointsEquiv e.symm U).injective
    rw [map_mul, map_mul, mul_comm]
  let S : CommGroupScheme (Spec (CommRingCat.of F)) := { C with comm := hcomm }
  refine ⟨S, c, ?_, hc⟩
  apply IsMaximalTorus.of_baseChange (K := K) hcl
  change IsMaximalTorus (T := D.obj S) ((𝔹).map c)
  apply (IsMaximalTorus.iso_comp_iff (T' := D.obj T) (T := D.obj S) e _).mp
  apply (congrArg (fun i => IsMaximalTorus (T := D.obj T) (G := (𝔹).obj J) i) he').mpr
  exact ((maximalTorusBaseChange F K H T t ht.1 ht.2.1).mp ht).comp_iso q

end DiagramFrameOrbit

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

/-- Every rational vector in a rebased orbit has a maximal torus as
its full scheme-theoretic centralizer. -/
theorem regularAt (R : A.residual.twist.Rebase y) (x : Additive (lieKernel R.twist.D F))
    (hx : x ∈ A.orbitAt R) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ R.twist.D),
      IsMaximalTorus j ∧ (Lie.elementCentralizer R.twist.D x.toMul).IsRepresentedBy j := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have := A.residual.red.smooth
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have hh := DiagramUnramifiedParameterProof.isClosedSubgroup_of_isConnectedFixed
    (T₀).α (T₀).pos (T₀).power (T₀).neutral
  obtain ⟨g, hg⟩ := hx
  let d := R.twist.D.affinePointsTarget R.twist.i 𝔸 g
  have hd : d ∈ R.twist.N := ⟨g, rfl⟩
  have hn : R.twist.N.map (MulAut.conj d⁻¹).toMonoidHom = R.twist.N :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (R.twist.N.le_normalizer (R.twist.N.inv_mem hd))
  apply DiagramFrameOrbit.regular hh R.closed A.residual.maximal x L.Z₀ (d⁻¹ * y)
  · change R.twist.N = (T₀).N.map _
    rw [map_mul]
    exact hn.symm.trans (by rw [R.neutral, Subgroup.map_map]; rfl)
  · rw [A.residual.square]
    exact A.stabilizer
  · rw [mul_smul, eq_inv_smul_iff, transport_eq, ← target_adjoint]
    change Lie.targetMapLinear R.twist.i Ω (adjoint R.twist.D Ω g _) = _
    rw [hg, A.image]

variable (R : A.residual.twist.Rebase y)

/-- Index the rational classes by the stable orbit quotient based at
an arbitrary rational vector of the rebased class. -/
abbrev classIndices (x : A.orbitAt R) :=
  letI := R.red.isAffineHom
  lieClassIndices Ω R.twist.D x.val

def classAt (x : A.orbitAt R) (q : A.classIndices R x) : Space R.twist.D :=
  letI := R.red.isAffineHom
  letI := R.red.smooth
  lieClassPoint Ω R.twist.D x.val q

theorem classAt_spec (x : A.orbitAt R) : letI := R.red.isAffineHom
    Finite (A.classIndices R x) ∧ LieOrbitRepresentatives (rationalPoints R.twist.D)
      (A.orbitAt R) (A.classAt R x) := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have he : A.orbitAt R = {v | LieConjugateOver Ω x.val v} :=
    Set.ext (A.orbitAt_iff R x.val x.property)
  obtain ⟨hf, hr⟩ := regularLieRepresentatives (K := Ω) R.twist.D x.val
    (A.regularAt R x.val x.property)
  exact ⟨hf, he.symm ▸ hr⟩

end DiagramFrame.Logarithm.Parameter
end Langlands.Endoscopy.Weighted
