import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetInputs
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.BaseChange.TwistedJacquetTraceCompression
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.Representation.Exponents.LeviJacquetContragredientDynamic

/-! # Realization of normalized twisted Jacquet traces at two compact levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Hecke Jacquet Shimura.LevelHecke
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private BaseChange.trace_eq_of_nilpotent_on_kernel from Langlands.BaseChange.TwistedJacquetTraceCompression
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

section Abstract
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {U D O : Subgroup G} {a : G}

/-- A vector of the permutation representation at the input level, fixed at the
output level, is represented functorially by a test with image in that level. -/
private theorem rectangularTest [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    (w : fixedVectors (permRep ℂ J.toSubgroup) K.toSubgroup) :
    ∃ f : SchwartzBruhat G, ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (hρ : IsSmooth ρ),
      (∀ v, integratedAction μ ρ hρ f v ∈ fixedVectors ρ K.toSubgroup) ∧
      (∀ v : fixedVectors ρ J.toSubgroup, integratedAction μ ρ hρ f v = frobenius ρ v w) := by
  let b := LevelCorner.expansion μ J hJ w.val
  let p := HeckeAlgebra.normalizedIndicator μ J hJ
  refine ⟨HeckeAlgebra.toTestFunction μ (b * p), ?_⟩
  intro V _ _ ρ hρ
  have hb (v : fixedVectors ρ J.toSubgroup) :
      heckeAction μ ρ hρ b v = (heckeAct ρ K.toSubgroup J.toSubgroup w v : V) :=
    (LevelCorner.expansion_action μ J hJ ρ hρ w.val v).trans
      (heckeAct_apply ρ K.toSubgroup J.toSubgroup w v).symm
  have hp (v : V) : integratedAction μ ρ hρ (HeckeAlgebra.toTestFunction μ (b * p)) v =
      heckeAction μ ρ hρ b (heckeAction μ ρ hρ p v) := by
    change heckeAction μ ρ hρ (b * p) v = _
    rw [map_mul, Module.End.mul_apply]
  constructor
  · intro v
    rw [hp]
    let y : fixedVectors ρ J.toSubgroup := ⟨_, heckeAction_normalizedIndicator_mem μ ρ hρ J hJ v⟩
    change heckeAction μ ρ hρ b y ∈ _
    rw [hb]
    exact (heckeAct ρ K.toSubgroup J.toSubgroup w y).property
  · intro v
    rw [hp, show heckeAction μ ρ hρ p v = (v : V) from
      heckeAction_normalizedIndicator_of_fixed μ ρ hρ J hJ v.property, hb]
    rfl

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

private def plain (i : H →ₜ* D) (hD : D ≤ Subgroup.normalizer U)
    (ρ : Representation ℂ G V) : Representation ℂ H (Coinvariants ρ U) :=
  (Jacquet.action ρ U D hD).comp i.toMonoidHom

private theorem plain_smooth (i : H →ₜ* D) (hD : D ≤ Subgroup.normalizer U)
    {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) : IsSmooth (plain i hD ρ) :=
  isSmooth_comp _ i.continuous (isSmooth_action ρ U D hD hρ)

private theorem fixed_plain (i : H →ₜ* D) (hi : Function.Surjective i)
    (hD : D ≤ Subgroup.normalizer U) (K : OpenSubgroup G) (L : OpenSubgroup H)
    (hKL : ∀ m, (i m).val ∈ K → m ∈ L)
    {ρ : Representation ℂ G V} {v : Coinvariants ρ U}
    (hv : v ∈ fixedVectors (plain i hD ρ) L.toSubgroup) :
    v ∈ fixedVectors (action ρ U D hD) (K.toSubgroup.comap D.subtype) := by
  rintro ⟨d, hd⟩
  obtain ⟨m, rfl⟩ := hi d
  exact hv ⟨m, hKL m hd⟩

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

private theorem plain_natural {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ν : Measure H) [ν.IsHaarMeasure] (i : H →ₜ* D) (hD : D ≤ Subgroup.normalizer U)
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (T : ρ.IntertwiningMap σ) (g : SchwartzBruhat H)
    (v : Coinvariants ρ U) :
    Jacquet.map U D hD T (integratedAction ν (plain i hD ρ) (plain_smooth i hD hρ) g v) =
      integratedAction ν (plain i hD σ) (plain_smooth i hD hσ) g (Jacquet.map U D hD T v) := by
  let R : (plain i hD ρ).IntertwiningMap (plain i hD σ) :=
    { toLinearMap := (Jacquet.map U D hD T).toLinearMap
      isIntertwining' := fun m => (Jacquet.map U D hD T).isIntertwining' (i m) }
  exact integratedAction_intertwiner ν (plain_smooth i hD hρ) (plain_smooth i hD hσ) R g v

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

private theorem trace_restrict (μ : Measure G) [μ.IsHaarMeasure]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (f : SchwartzBruhat G) (X : Submodule ℂ V) (hfin : FiniteDimensional ℂ X)
    (hT : ((integratedAction μ ρ hρ.1 f).comp A).range ≤ X) :
    BaseChange.twistedDistribution μ ρ hρ A f =
      LinearMap.trace ℂ X (FiniteRankEnd.onSubspace ((integratedAction μ ρ hρ.1 f).comp A) X hT) := by
  rw [BaseChange.twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ X hT]
  rfl

set_option maxHeartbeats 1800000 in
/-- The origin is inserted on the permutation representation before lifting.
The input level need only fix the twisted images of output-level vectors. -/
private theorem compression (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (i : H →ₜ* D) (hi : Function.Surjective i)
    (hD : D ≤ Subgroup.normalizer U) (z : G)
    (K J : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set G))
    (ha : IsIwahoriContraction K U D O a)
    (hs : Function.Surjective (stableImageJacquetMap (permRep ℂ J.toSubgroup)
      (BaseChange.isSmooth_levelPermutation J) K hK a U D hD))
    (L : OpenSubgroup H) (hKL : ∀ m, (i m).val ∈ K → m ∈ L)
    (g g' : SchwartzBruhat H) (hg : g' ∈ TestFunction.biInvariant L.toSubgroup L.toSubgroup) :
    ∃ f : SchwartzBruhat G, ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V),
      (∀ v ∈ fixedVectors ρ K.toSubgroup, A v ∈ fixedVectors ρ J.toSubgroup) →
      ∀ (σ : Representation ℂ H (Coinvariants ρ U)) (hσ : IsAdmissible σ)
        (B : Module.End ℂ (Coinvariants ρ U)),
      (∀ v, integratedAction ν σ hσ.1 g (B (mk ρ U v)) =
        integratedAction ν (plain i hD ρ) (plain_smooth i hD hρ.1) g'
          (mk ρ U (ρ z (A v)))) →
      BaseChange.twistedDistribution μ ρ hρ A f =
        BaseChange.twistedDistribution ν σ hσ B g := by
  let P := permRep ℂ J.toSubgroup
  let hP := BaseChange.isSmooth_levelPermutation J
  let δ := unitElement (R := ℂ) J.toSubgroup
  let R := integratedAction ν (plain i hD P) (plain_smooth i hD hP) g'
  let y := R (mk P U (P z δ))
  have hy : y ∈ fixedVectors (action P U D hD) (K.toSubgroup.comap D.subtype) :=
    fixed_plain i hi hD K L hKL (integratedAction_mem_fixedVectors ν (plain i hD P)
      (plain_smooth i hD hP) hg _)
  obtain ⟨w, hw⟩ := hs ⟨y, hy⟩
  have hw' : mk P U w.val.val = y := congrArg Subtype.val hw
  obtain ⟨f, hf⟩ := rectangularTest.{u} μ K J hJ w.val
  refine ⟨f, ?_⟩
  intro V _ _ ρ hρ A hA σ hσ B hB
  let X := fixedVectors ρ K.toSubgroup
  let Y := fixedVectors (action ρ U D hD) (K.toSubgroup.comap D.subtype)
  let q : X →ₗ[ℂ] Y := fixedJacquetMap ρ U D hD K.toSubgroup
  let Z := stableImage ρ hρ.1 K hK a
  let e := stableImageJacquetMap ρ hρ.1 K hK a U D hD
  have fx : FiniteDimensional ℂ X := hρ.2 K
  have fy : FiniteDimensional ℂ Y :=
    finiteDimensional_fixedVectors_action_of_iwahoriContraction ρ hρ.1 hK ha hD fx
  have he : Function.Bijective e :=
    stableImageJacquetMap_bijective_of_iwahoriContraction ρ hρ.1 hK ha hD fx
  have hq : Function.Surjective q := fun t =>
    let ⟨v, hv⟩ := he.2 t
    ⟨v.val, hv⟩
  let T := (integratedAction μ ρ hρ.1 f).comp A
  let S := (integratedAction ν σ hσ.1 g).comp B
  have hT : T.range ≤ X := by
    rintro _ ⟨v, rfl⟩
    exact (hf ρ hρ.1).1 (A v)
  have hS : S.range ≤ Y := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨v, rfl⟩ := mk_surjective ρ U t
    change integratedAction ν σ hσ.1 g (B (mk ρ U v)) ∈ Y
    rw [hB]
    exact fixed_plain i hi hD K L hKL (integratedAction_mem_fixedVectors ν (plain i hD ρ)
      (plain_smooth i hD hρ.1) hg _)
  let T' := FiniteRankEnd.onSubspace T X hT
  let S' := FiniteRankEnd.onSubspace S Y hS
  have hmap (v : X) : T' v ∈ Z ∧ q (T' v) = S' (q v) := by
    let b : fixedVectors ρ J.toSubgroup := ⟨A v, hA v v.property⟩
    let F := frobenius ρ b
    have hd : F δ = A v := frobenius_unitElement ρ b
    have ht : T' v = fixedVectorsMap F K.toSubgroup w.val :=
      Subtype.ext ((hf ρ hρ.1).2 b)
    rw [ht]
    refine ⟨fixedVectorsMap_mem_stableImage P ρ hP hρ.1 K hK a F w.val w.property, ?_⟩
    apply Subtype.ext
    change mk ρ U (F w.val.val) = integratedAction ν σ hσ.1 g (B (mk ρ U v))
    rw [hB, ← Jacquet.map_mk U D hD F, hw']
    change Jacquet.map U D hD F (integratedAction ν (plain i hD P)
      (plain_smooth i hD hP) g' (mk P U (P z δ))) = _
    rw [plain_natural ν i hD hP hρ.1 F, Jacquet.map_mk,
      Representation.IntertwiningMap.isIntertwining P ρ F, hd]
  have hnil : ∃ r : ℕ, ∀ v ∈ q.ker, (T' ^ r) v = 0 := by
    refine ⟨1, fun v hv => ?_⟩
    have h0 : e ⟨T' v, (hmap v).1⟩ = e 0 := by
      rw [map_zero]
      change q (T' v) = 0
      rw [(hmap v).2, show q v = 0 from hv, map_zero]
    rw [pow_one]
    exact congrArg Subtype.val (he.1 h0)
  rw [trace_restrict μ ρ hρ A f X fx hT, trace_restrict ν σ hσ B g Y fy hS]
  exact @BaseChange.trace_eq_of_nilpotent_on_kernel X Y _ _ _ _ fx fy q hq T' S'
    (LinearMap.ext fun v => (hmap v).2) hnil

end Abstract

open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open private CompactInduction.open_basis CompactInduction.omega_lc from
  Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
open Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

local notation "G₀" => rationalPoints M.G
local notation "H₀" => rationalPoints N.G

/-- Shrink the input level into the twisted image of the output level and of
the kernel of the twisting character. -/
private theorem inputLevel (K : OpenSubgroup G₀) :
    ∃ J : OpenSubgroup G₀, IsCompact (J : Set G₀) ∧
      ∀ x ∈ J, ∃ k ∈ K, (M.D.ω k : ℂ) = 1 ∧ rationalPoints.mapEquiv M.α k = x := by
  let e := rationalPoints.mapEquiv M.α
  have hc : Continuous e.symm := continuous_rationalPointMap F M.α.inv.hom.hom
  have ho := (K.isOpen.inter ((CompactInduction.omega_lc M).isOpen_fiber 1)).preimage hc
  have h1 : (1 : G₀) ∈ e.symm ⁻¹' ((K : Set G₀) ∩ {k | (M.D.ω k : ℂ) = 1}) := by
    simp
  obtain ⟨J, hJ, h⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G₀).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 _ (ho.mem_nhds h1)
  exact ⟨J, hJ, fun x hx => ⟨e.symm x, (h hx).1, (h hx).2, e.apply_symm_apply x⟩⟩

private theorem chartEmbedding (Q : SourceLevi M N) : Topology.IsEmbedding Q.L.chart.i := by
  have : IsClosedImmersion (Q.L.levi ≫ Q.L.incl).hom.hom.left := Q.L.leviClosed
  have he : Topology.IsClosedEmbedding (rationalPoints.map (Q.L.levi ≫ Q.L.incl)) :=
    isClosedEmbedding_rationalPointMap F (Q.L.levi ≫ Q.L.incl).hom.hom
  rw [show ⇑Q.L.chart.i = ⇑(rationalPoints.map (Q.L.levi ≫ Q.L.incl)) from funext Q.L.points]
  exact he.isEmbedding

open GroupScheme.Dynamic in
set_option maxHeartbeats 850000 in
private theorem levels (Q : SourceLevi M N) (L : OpenSubgroup H₀) :
    ∃ (D O : Subgroup G₀) (a : G₀) (hD : D ≤ Subgroup.normalizer Q.L.chart.U)
      (i : H₀ →ₜ* D), Function.Surjective i ∧ (∀ m, (i m).val = Q.L.chart.i m) ∧
      ∃ (K : OpenSubgroup G₀) (hK : IsCompact (K : Set G₀)),
      (∀ m, (i m).val ∈ K → m ∈ L) ∧ IsIwahoriContraction K Q.L.chart.U D O a ∧
      ∀ J : OpenSubgroup G₀, Function.Surjective (stableImageJacquetMap
        (permRep ℂ J.toSubgroup) (BaseChange.isSmooth_levelPermutation J)
        K hK a Q.L.chart.U D hD) := by
  let P := Q.L
  let : NonarchimedeanGroup G₀ := CompactInduction.open_basis M
  obtain ⟨ψ, _, _, hp⟩ := P.exists_invariantCocharacter
  let χ := ψ ≫ P.levi ≫ P.incl
  have hr := range_comp_radical_eq_unipotent_of_reductive P.reductive χ P.incl hp
    P.radical P.unipotent.1
  have hu : Q.L.chart.U = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := P.range.trans
    (congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _))) hr)
  rw [hu]
  let D := (centralizer χ).carrier (Over.mk (𝟙 _))
  have hD : D ≤ Subgroup.normalizer ((Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))) :=
    centralizer_le_normalizer_unipotent χ _
  have hrange : Q.L.chart.i.toMonoidHom.range = D := by
    rw [show Q.L.chart.i.toMonoidHom = rationalPoints.map (P.levi ≫ P.incl)
      from MonoidHom.ext P.points]
    exact congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _)))
      (P.leviRepresents ψ hp).2
  let i : H₀ →ₜ* D :=
    { toMonoidHom := Q.L.chart.i.toMonoidHom.codRestrict D (fun m => hrange ▸ ⟨m, rfl⟩)
      continuous_toFun := Q.L.chart.i.continuous.subtype_mk _ }
  have hi : Function.Surjective i := by
    intro d
    obtain ⟨m, hm⟩ := show d.val ∈ Q.L.chart.i.toMonoidHom.range from hrange.symm ▸ d.property
    exact ⟨m, Subtype.ext hm⟩
  obtain ⟨B, hB, hBL⟩ := (chartEmbedding Q).isInducing.isOpen_iff.mp L.isOpen
  have h1 : (1 : G₀) ∈ B := by
    rw [← map_one Q.L.chart.i]
    exact show (1 : H₀) ∈ Q.L.chart.i ⁻¹' B from hBL.symm ▸ L.one_mem
  obtain ⟨a, hc, ha⟩ := dynamic_exists_central_hasOppositeIwahoriContractionBasis P.reductive χ
  obtain ⟨K, hK, hKB, hcon, _⟩ := ha B hB h1
  refine ⟨D, _, a, hD, i, hi, fun _ => rfl, K, hK, ?_, hcon, ?_⟩
  · intro m hm
    change m ∈ (L : Set H₀)
    rw [← hBL]
    exact hKB hm
  intro J
  obtain ⟨b, hb⟩ := uniformCompressionStabilization.{0,0} F M.G P.reductive χ K hK a hc hcon
  obtain ⟨hstable, hsplit⟩ := hb _ (permRep ℂ J.toSubgroup) (BaseChange.isSmooth_levelPermutation J)
  exact (stableImageJacquetMap_bijective_of_stationaryRanges _ _ hK hcon hD
    ⟨b, fun n hn => (hstable n hn).1.symm.trans (hstable b le_rfl).1⟩ hsplit).2

/-- Absorb both the ordinary normalization and the origin normalization into
the test for the unnormalized action. -/
private def scaled (Q : SourceLevi M N) (g : Tests N) : Tests N :=
  ⟨fun m => g m * (Q.L.chart.root m : ℂ)⁻¹,
    g.property.1.comp₂ Q.L.chart.smooth (fun c r => c * (r : ℂ)⁻¹),
    g.property.2.mul_right⟩

private theorem normalized (Q : SourceLevi M N) (g : Tests N)
    {D : Subgroup G₀} (hD : D ≤ Subgroup.normalizer Q.L.chart.U)
    (i : H₀ →ₜ* D) (hi : ∀ m, (i m).val = Q.L.chart.i m)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G₀ V) (hρ : IsSmooth ρ) (A : Module.End ℂ V)
    (σ : Representation ℂ H₀ (Coinvariants ρ Q.L.chart.U)) (hσ : IsSmooth σ)
    (B : Module.End ℂ (Coinvariants ρ Q.L.chart.U))
    (hs : ∀ m v, σ m (mk ρ Q.L.chart.U v) =
      ((Q.L.chart.root 1 : ℂ) / (Q.L.chart.root m : ℂ)) •
      mk ρ Q.L.chart.U (ρ (Q.L.chart.i m) v))
    (hb : ∀ v, B (mk ρ Q.L.chart.U v) = (Q.L.chart.root 1 : ℂ)⁻¹ •
      mk ρ Q.L.chart.U (ρ Q.L.z (A v))) (v : V) :
    integratedAction N.D.dg σ hσ g (B (mk ρ Q.L.chart.U v)) =
      integratedAction N.D.dg (plain i hD ρ) (plain_smooth i hD hρ) (scaled Q g)
        (mk ρ Q.L.chart.U (ρ Q.L.z (A v))) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero, integratedAction_dual, integratedAction_dual]
  congr 1
  funext m
  have he (x : V) : plain i hD ρ m (mk ρ Q.L.chart.U x) =
      mk ρ Q.L.chart.U (ρ (Q.L.chart.i m) x) := by
    rw [← hi m]
    rfl
  rw [hb, map_smul, hs, he, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : (Q.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.L.chart.positive 1).ne'
  change _ = g m * (Q.L.chart.root m : ℂ)⁻¹ * _
  rw [div_eq_mul_inv, ← mul_assoc (Q.L.chart.root 1 : ℂ)⁻¹,
    ← mul_assoc (Q.L.chart.root 1 : ℂ)⁻¹, inv_mul_cancel₀ h1, one_mul, mul_assoc]

set_option maxHeartbeats 650000 in
/-- Realization for arbitrary admissible twisted pairs in rational source charts. -/
theorem realization : Realization.{u} := by
  intro F _ _ _ _ _ M N _ _ Q g
  obtain ⟨L, _, _, hL⟩ := TestFunction.commonCompactOpenBiInvariance (rationalPoints N.G)
    {scaled Q g} ⊤
  obtain ⟨D, O, a, hD, i, hi, he, K, hK, hKL, ha, hs⟩ := levels Q L
  obtain ⟨J, hJ, hJK⟩ := inputLevel (M := M) K
  obtain ⟨f, hf⟩ := compression.{u} M.D.dg N.D.dg i hi hD Q.L.z K J hK hJ ha
    (hs J) L hKL g (scaled Q g) (hL _ (Finset.mem_singleton_self _))
  refine ⟨f, ?_⟩
  intro V _ _ ρ hρ A hA t ht
  obtain ⟨σ, hσ, B, hs, hb, rfl⟩ := ht
  refine hf ρ hρ A ?_ σ hσ B (normalized Q g hD i he ρ hρ.1 A σ hσ.1 B hs hb)
  intro v hv j
  obtain ⟨k, hk, hw, hkj⟩ := hJK j.val j.property
  change ρ j.val (A v) = A v
  rw [← hkj, hA, hw, show ρ k v = v from hv ⟨k, hk⟩, one_smul]

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
