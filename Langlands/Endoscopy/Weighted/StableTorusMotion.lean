import Langlands.Endoscopy.Weighted.ShiftedStableLift
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.BaseChange.TwistedCharacter.SliceCentralizerMeasures

/-! # Stable transport of rational Lie stabilizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.StableTorusMotion
open StableOrbit TwistedConjugacy MulAction QuotientIntegration

section
variable {Γ H V : Type*} [Group Γ] [Group H] [MulDistribMulAction Γ H] [MulAction Γ V]
  [MulAction H V] [SMulDistribClass Γ H V]

theorem rational_conj_iff {x y : fixedPoints Γ V} (g : H) (hg : g • x.val = y.val)
    (hab : ∀ a ∈ isotropy H x, ∀ b ∈ isotropy H x, Commute a b) (s : H) :
    (s ∈ isotropy H x ∧ s ∈ fixedGroup Γ H) ↔
      (g * s * g⁻¹ ∈ isotropy H y ∧ g * s * g⁻¹ ∈ fixedGroup Γ H) := by
  have hmem : g * s * g⁻¹ ∈ isotropy H y ↔ s ∈ isotropy H x := by
    change (g * s * g⁻¹) • y.val = y.val ↔ s • x.val = x.val
    rw [← hg, mul_smul, inv_smul_smul, mul_smul, (MulAction.injective g).eq_iff]
  rw [hmem]
  apply and_congr_right
  intro hs
  let u : Transporter H x := ⟨g, by rw [hg]; exact y.property⟩
  have hc (σ : Γ) : (σ • g) * s * (σ • g)⁻¹ = g * s * g⁻¹ := by
    have hm : g⁻¹ * (σ • g) * s = s * (g⁻¹ * (σ • g)) :=
      (hab _ ((transporterCocycle H x u).val σ).property s hs).eq
    calc
      _ = g * (g⁻¹ * (σ • g) * s) * (σ • g)⁻¹ := by group
      _ = _ := by rw [hm]; group
  change (∀ σ : Γ, σ • s = s) ↔ ∀ σ : Γ, σ • (g * s * g⁻¹) = g * s * g⁻¹
  apply forall_congr'
  intro σ
  rw [smul_mul', smul_mul', smul_inv', ← hc σ, mul_left_inj, mul_right_inj]

end

section
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

variable [IsTopologicalGroup H]

theorem exists_conjugation (j : G →* H) (hi : IsEmbedding j) (T U : Subgroup G)
    (g : H) (h : ∀ s : H, s ∈ T.map j ↔ g * s * g⁻¹ ∈ U.map j) :
    ∃ e : T ≃ₜ* U, ∀ t : T, j (e t).val = g * j t.val * g⁻¹ := by
  let c : H ≃ₜ* H :=
    { toMulEquiv := MulAut.conj g
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := by
        change Continuous (fun s : H => g⁻¹ * s * g)
        simpa only [inv_inv] using IsTopologicalGroup.continuous_conj g⁻¹ }
  let f := subgroupContinuousMulEquiv c (T.map j) (U.map j) (fun s => (h s).symm)
  let l := BaseChange.subgroupMapContinuousMulEquiv j hi T
  let r := BaseChange.subgroupMapContinuousMulEquiv j hi U
  refine ⟨(l.trans f).trans r.symm, fun t => ?_⟩
  exact congrArg Subtype.val (r.apply_symm_apply (f (l t)))

end

open GroupScheme RationalLie GeometricLie LeviCoverIndexProof LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology

universe u
variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

omit [IsAffine M.X.left] in
theorem stabilizer_iff {K : Type u} [Field K] [Algebra F K] (x : Space M) (t : rationalPoints M) :
    pointExtend F K M t ∈ isotropy (Points K M) (extend K M x) ↔
      t ∈ stabilizer (rationalPoints M) x := by
  change GaloisPoint.extend F K M (AffineWeil.sectionsCoeffEquiv F M t) •
    (extend K M x).val = (extend K M x).val ↔ t • x = x
  rw [← extend_smul]
  exact ⟨fun h => Lie.lieKernelMapLinear_base_injective F K M h,
    fun h => congrArg (fun y => (extend K M y).val) h⟩

theorem map_stabilizer_iff {K : Type u} [Field K] [Algebra F K] [IsGalois F K]
    (x : Space M) (s : Points K M) :
    s ∈ (stabilizer (rationalPoints M) x).map (pointExtend F K M) ↔
      s ∈ isotropy (Points K M) (extend K M x) ∧ s ∈ fixedGroup (K ≃ₐ[F] K) (Points K M) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(stabilizer_iff x t).mpr ht, fun σ => conjugate_pointExtend M σ t⟩
  · rintro ⟨hs, hfix⟩
    obtain ⟨t, rfl⟩ := exists_pointExtend_eq M s hfix
    exact ⟨t, (stabilizer_iff x t).mp hs, rfl⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
attribute [local instance] sepClosureTopology
local instance pointTop : TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- The conjugation supplied by a geometric transporter of rational Lie
vectors with commutative stabilizer descends to a topological group
isomorphism on their rational stabilizers. -/
def stabilizerEquiv {x y : Space M} (g : Points Ω M)
    (hg : g • (extend Ω M x).val = (extend Ω M y).val)
    (hab : ∀ a ∈ isotropy (Points Ω M) (extend Ω M x),
      ∀ b ∈ isotropy (Points Ω M) (extend Ω M x), Commute a b) :
    {e : stabilizer (rationalPoints M) x ≃ₜ* stabilizer (rationalPoints M) y //
      ∀ t, pointExtend F Ω M (e t).val = g * pointExtend F Ω M t.val * g⁻¹} := by
  apply Classical.indefiniteDescription
  let : IsTopologicalRing Ω := DiagramExp.sep_isTopologicalRing (F := F)
  let : TopologicalSpace (Points Ω M) :=
    @GroupScheme.affinePointsTopologicalSpace (CommRingCat.of F) M
      (CommAlgCat.of (CommRingCat.of F) Ω) (inferInstanceAs (TopologicalSpace Ω))
  let : IsTopologicalGroup (Points Ω M) :=
    @GroupScheme.affinePointsIsTopologicalGroup (CommRingCat.of F) M _
      (CommAlgCat.of (CommRingCat.of F) Ω) (inferInstanceAs (TopologicalSpace Ω))
      (inferInstanceAs (IsTopologicalRing Ω))
  have hi : IsEmbedding (pointExtend F Ω M) :=
    IsEmbedding.subtypeVal.comp (GaloisPoint.rationalFixedHomeomorph F Ω M
      (DiagramExp.sep_isInducing_algebraMap (F := F))).isEmbedding
  apply exists_conjugation _ hi
  intro s
  rw [map_stabilizer_iff, map_stabilizer_iff]
  exact rational_conj_iff g hg hab s

end Langlands.Endoscopy.Weighted.StableTorusMotion
