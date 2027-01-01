import Langlands.Stabilization.Local.WeightedPadic.OrbitImprimitivity
import Langlands.Stabilization.Local.WeightedPadic.OrbitInductionTrace
import Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof
import Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensity

/-! # Admissible fibers on a parabolic quotient -/

noncomputable section
open Classical Topology Filter
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells

universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The negative translates of a vector eventually lie in a single finite-dimensional
space and are fixed by `u`. Their span is stable under the negative translation,
so it contains the original vector as well. -/
theorem trivial_of_contraction {G : Type} [Group G] [TopologicalSpace G]
    {τ : Representation ℂ G V} (hτ : IsAdmissible τ) (c u : G)
    (h : ∀ J : OpenSubgroup G, ∃ K : OpenSubgroup G, ∀ᶠ n : ℕ in atTop,
      (∀ p ∈ K, c^n * p * (c^n)⁻¹ ∈ J) ∧ c^n * u * (c^n)⁻¹ ∈ J)
    (v : V) : τ u v = v := by
  obtain ⟨J, hv⟩ := hτ.1 v
  obtain ⟨K, hK⟩ := h J
  obtain ⟨N, hN⟩ := eventually_atTop.1 hK
  let f (n : ℕ) := τ (c ^ n)⁻¹ v
  have hs (n : ℕ) : τ c⁻¹ (f n) = f (n+1) := by
    simp only [f, pow_succ, mul_inv_rev, map_mul, Module.End.mul_apply]
  have hfix (n : ℕ) (p : G) (hp : c^n * p * (c^n)⁻¹ ∈ J) : τ p (f n) = f n := by
    have he : τ (c^n * p * (c^n)⁻¹) v = v := hv ⟨_, hp⟩
    apply (Function.LeftInverse.injective (τ.inv_self_apply (c^n)))
    simp only [f, map_mul, Module.End.mul_apply, τ.self_inv_apply] at he ⊢
    exact he
  let W := Submodule.span ℂ (f '' Set.Ici N)
  have hw : W ≤ fixedVectors τ K.toSubgroup := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩ p
    exact hfix n p.val ((hN n hn).1 _ p.property)
  have hu : W ≤ LinearMap.ker (τ u - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hfix n u (hN n hn).2))
  have hc : W ≤ W.comap (τ c⁻¹) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    change τ c⁻¹ (f n) ∈ W
    rw [hs]
    exact Submodule.subset_span ⟨n+1, Nat.le_succ_of_le hn, rfl⟩
  let A : Module.End ℂ W := (τ c⁻¹).restrict (fun _ h => hc h)
  have : Module.Finite ℂ (fixedVectors τ K.toSubgroup) := hτ.2 K
  have : Module.Finite ℂ W := Module.Finite.of_injective (Submodule.inclusion hw)
    (Submodule.inclusion_injective hw)
  have hinj := Function.LeftInverse.injective (τ.inv_self_apply c⁻¹)
  have hsur : Function.Surjective A := LinearMap.injective_iff_surjective.mp fun _ _ h =>
    Subtype.ext (hinj (congrArg Subtype.val h))
  have hmem (n : ℕ) : f n ∈ W → v ∈ W := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      intro hn
      obtain ⟨w, hw⟩ := hsur ⟨_, hn⟩
      have he : τ c⁻¹ w.val = f (n+1) := congrArg Subtype.val hw
      rw [← hs] at he
      exact ih ((hinj he) ▸ w.property)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    (hu (hmem N (Submodule.subset_span ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩))))

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "r" => L.L.chart.root
local notation "i₀" => L.L.chart.i
local notation "α₀" => rationalPoints.mapEquiv X.α

/-- Levi coordinates of a parabolic point. -/
def base : parabolic L →* M₀ := (InducedSections.leviEquiv L).symm.toMonoidHom.comp
  (InducedSections.decomp L).projection

theorem base_continuous : Continuous (base L) :=
  (InducedSections.leviEquiv L).symm.continuous.comp
    (continuous_projection_pointImage L.L.incl L.L.levi L.L.radical L.L.parabolic
      L.L.rational L.L.unipotent L.L.decomposition)

theorem i_base (p : parabolic L) : i₀ (base L p) = ((InducedSections.decomp L).projection p).val := by
  rw [L.L.points]
  exact congrArg Subtype.val ((InducedSections.leviEquiv L).apply_symm_apply _)

def embed : M₀ →* parabolic L := L.L.chart.i.toMonoidHom.codRestrict _ fun m => by
  change i₀ m ∈ parabolic L
  rw [L.L.points]
  exact (InducedSections.decomp L).levi_le (InducedSections.leviEquiv L m).property

theorem embed_val (m : M₀) : (embed L m).val = i₀ m := rfl

theorem embed_continuous : Continuous (embed L) := L.L.chart.i.continuous.subtype_mk _

@[simp] theorem base_embed (m : M₀) : base L (embed L m) = m := by
  have he : embed L m = ⟨(InducedSections.leviEquiv L m).val,
      (InducedSections.decomp L).levi_le (InducedSections.leviEquiv L m).property⟩ :=
    Subtype.ext (L.L.points m)
  rw [he]
  exact ((congrArg (InducedSections.leviEquiv L).symm
    ((InducedSections.decomp L).projection_levi _))).trans
      ((InducedSections.leviEquiv L).symm_apply_apply m)

theorem u_le : L.L.chart.U ≤ parabolic L := by
  rw [L.L.range]
  exact (InducedSections.decomp L).unipotent_le

theorem base_eq_one (p : parabolic L) : base L p = 1 ↔ p.val ∈ L.L.chart.U := by
  rw [L.L.range, ← (InducedSections.decomp L).projection_eq_one_iff]
  exact map_eq_one_iff _ (InducedSections.leviEquiv L).symm.injective

theorem residual (p : parabolic L) : (i₀ (base L p))⁻¹ * p.val ∈ L.L.chart.U := by
  rw [i_base, L.L.range]
  exact (InducedSections.decomp L).projection_inv_mul_mem p

open GroupScheme.Dynamic BruhatTits.DynamicUnipotentContainment in
/-- Admissibility for the parabolic forces trivial action of its radical. -/
theorem trivial_radical {τ : Representation ℂ (parabolic L) V} (hτ : IsAdmissible τ)
    (u : parabolic L) (hu : u.val ∈ L.L.chart.U) (v : V) : τ u v = v := by
  obtain ⟨ψ, _, _, hp⟩ := L.L.exists_invariantCocharacter
  let χ := ψ ≫ L.L.levi ≫ L.L.incl
  have h := range_comp_radical_eq_unipotent_of_reductive L.L.reductive χ L.L.incl hp
    L.L.radical L.L.unipotent.1
  have hU : L.L.chart.U = unipotentPoints χ := L.L.range.trans
    (congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _))) h)
  have hm : (centralizer χ).carrier (Over.mk (𝟙 _)) = pointImage (L.L.levi ≫ L.L.incl) :=
    congrArg (fun H : SubgroupFunctor X.G => H.carrier (Over.mk (𝟙 _)))
      (L.L.rational.centralizer_eq_of_dynamicParabolic L.L.reductive ψ hp)
  obtain ⟨t, ht⟩ := exists_unit_tendsto_pow_zero (F := F)
  let c : parabolic L := ⟨cocharPoint χ t, (InducedSections.decomp L).levi_le
    (hm ▸ cocharPoint_mem_centralizer χ t)⟩
  apply trivial_of_contraction hτ c u _ v
  intro J
  obtain ⟨W, ho, he⟩ := isOpen_induced_iff.mp J.isOpen
  have hw : W ∈ 𝓝 (1 : G₀) := ho.mem_nhds
    (show (1 : parabolic L) ∈ Subtype.val ⁻¹' W by rw [he]; exact J.one_mem)
  let a : parabolic L → unipotentPoints χ := fun p => ⟨(i₀ (base L p))⁻¹ * p.val,
    hU ▸ residual L p⟩
  have ha : Continuous a := ((L.L.chart.i.continuous.comp (base_continuous L)).inv.mul
    continuous_subtype_val).subtype_mk _
  have hlim := (tendsto_cocharPoint_pow_conj χ t ht (a 1)).comp
    (tendsto_id.prodMap (ha.tendsto 1))
  obtain ⟨s, hs, b, hb, hsb⟩ := eventually_prod_iff.mp (hlim.eventually (eventually_mem_set.mpr hw))
  obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _ hb
  refine ⟨K ⊓ OpenSubgroup.comap ((embed L).comp (base L))
    ((embed_continuous L).comp (base_continuous L)) J, ?_⟩
  let u' : unipotentPoints χ := ⟨u.val, hU ▸ hu⟩
  have hlim' := (tendsto_cocharPoint_pow_conj χ t ht u').comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := u')))
  filter_upwards [hs, hlim'.eventually (eventually_mem_set.mpr hw)] with n hn hun
  have mem (q : parabolic L) (hq : c.val^n * q.val * (c.val^n)⁻¹ ∈ W) :
      c^n * q * (c^n)⁻¹ ∈ J := by
    change _ ∈ (J : Set (parabolic L))
    rw [← he]
    exact hq
  refine ⟨fun p hp => ?_, mem u hun⟩
  let m := embed L (base L p)
  have hmc : Commute m c := by
    apply Subtype.ext
    refine (commute_cocharPoint χ ?_ t).eq
    rw [hm, show m.val = _ from embed_val L (base L p), i_base]
    exact ((InducedSections.decomp L).projection p).property
  have hma := mem (m⁻¹ * p) (hsb hn (hK hp.1))
  have hJ := J.mul_mem (show m ∈ J from hp.2) hma
  rwa [← mul_assoc, ← mul_assoc, (hmc.pow_right n).eq, mul_assoc (c^n), mul_inv_cancel_left] at hJ

open BaseChange
open private Separation.ratio Separation.ratio_open Separation.root_auto Separation.originLevi
  from Langlands.Stabilization.Local.WeightedPadic.SourceJacquetActionProof

private theorem admissible_levi {τ : Representation ℂ (parabolic L) V} (hτ : IsAdmissible τ) :
    IsAdmissible (τ.comp (embed L)) := by
  constructor
  · intro v
    obtain ⟨J, hJ⟩ := hτ.1 v
    exact ⟨OpenSubgroup.comap _ (embed_continuous L) J, fun j => hJ ⟨_, j.property⟩⟩
  intro J
  let K := OpenSubgroup.comap _ (base_continuous L) J
  have : Module.Finite ℂ (fixedVectors τ K.toSubgroup) := hτ.2 K
  have hw : fixedVectors (τ.comp (embed L)) J.toSubgroup ≤ fixedVectors τ K.toSubgroup := by
    intro v hv p
    let m := embed L (base L p.val)
    have hm : τ m v = v := hv ⟨_, p.property⟩
    have h := trivial_radical L hτ (m⁻¹ * p.val) (residual L p.val) v
    change τ p.val v = v
    conv_lhs => rw [← mul_inv_cancel_left m p.val, map_mul, Module.End.mul_apply, h, hm]
  exact Module.Finite.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)

include L in
/-- Covariance of a nonzero distribution detects the fixed-center condition. -/
theorem admissible_of_covariant (hX : AdmissibleCharacter X) (d : Dist M) (hd : d ≠ 0)
    (he : ∀ a g, d (Hecke.TestFunction.pullback
      (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) a) g) =
        (M.D.ω a : ℂ) * d g) : AdmissibleCharacter M := by
  constructor
  · intro g
    rw [L.measures.character]
    exact hX.1 _
  intro z hz hz'
  obtain ⟨g, hg⟩ : ∃ g, d g ≠ 0 := by
    by_contra! h
    exact hd (LinearMap.ext h)
  have h := he z g
  have hp : Hecke.TestFunction.pullback
      (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) z) g = g := by
    ext y
    change g (z * y * (rationalPoints.mapEquiv M.α z)⁻¹) = g y
    rw [hz', ← Subgroup.mem_center_iff.mp hz y, mul_inv_cancel_right]
  rw [hp] at h
  exact Units.ext (mul_right_cancel₀ hg (h.symm.trans (one_mul _).symm))

/-- A twisted system of clopen projections yields a trace induced from the Levi,
unless the trace vanishes. Only preservation of the kernel at the origin is needed. -/
theorem trace_of_cuts [CharZero F] (hX : AdmissibleCharacter X)
    (ρ : Representation ℂ G₀ V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (hA : ∀ g v, ρ (α₀ g) (A v) = (X.D.ω g : ℂ) • A (ρ g v))
    (D : Cuts (parabolic L) ρ) (hs : ∀ v ∈ D.away, ρ L.L.z (A v) ∈ D.away) :
    twistedDistribution X.D.dg ρ hρ A = 0 ∨ AdmissibleCharacter M ∧
      ∃ d : Dist M, (∀ a g, d (Hecke.TestFunction.pullback
        (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) a) g) =
          (M.D.ω a : ℂ) * d g) ∧ twistedDistribution X.D.dg ρ hρ A = induce L d := by
  have hD := D.admissible hρ
  let π := Langlands.twist (Separation.ratio L) (D.act.comp (embed L))
  have hπ : IsAdmissible π := (isAdmissible_twist_iff _ _ (Separation.ratio_open L)).mpr
    (admissible_levi L hD)
  let B := (r 1 : ℂ)⁻¹ • D.away.mapQ D.away ((ρ L.L.z).comp A) hs
  have hB (v : V) : B (D.ev v) = (r 1 : ℂ)⁻¹ • D.ev (ρ L.L.z (A v)) := rfl
  have hτ (m : M₀) (v : V) : π m (D.ev v) =
      ((r 1 : ℂ) / r m) • D.ev (ρ (i₀ m) v) := rfl
  have hr (m : M₀) : (r m : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive m).ne'
  have ho (m : M₀) (a : L.L.chart.U) (w : D.Fiber) :
      D.act (embed L m * ⟨a.val, u_le L a.property⟩) w = ((r m : ℂ) / r 1) • π m w := by
    rw [map_mul, Module.End.mul_apply, trivial_radical L hD ⟨a.val, u_le L a.property⟩ a.property]
    change _ = ((r m : ℂ) / r 1) • (((r 1 : ℂ) / r m) • D.act (embed L m) w)
    rw [smul_smul, div_mul_div_cancel₀ (hr 1), div_self (hr _), one_smul]
  have E : EvaluationModel L ρ A π B D.ev := by
    refine ⟨D.separates, ?_, fun m a v => ho m a (D.ev v), ?_, hA⟩
    · intro f hf hc
      apply D.lifts hρ.1 f hf
      intro p g
      let a : L.L.chart.U := ⟨_, residual L p⟩
      have h : p = embed L (base L p) * ⟨a.val, u_le L a.property⟩ :=
        Subtype.ext (mul_inv_cancel_left (i₀ (base L p)) p.val).symm
      rw [h, ho]
      exact hc (base L p) a g
    · intro v
      rw [hB, smul_inv_smul₀ (hr _)]
  have he := EvaluationModel.trace hρ hπ E
  let d := twistedDistribution M.D.dg π hπ B
  by_cases hd : d = 0
  · left
    exact he.trans ((congrArg (induce L) hd).trans (map_zero _))
  have hi (m : M₀) (w : D.Fiber) : π (rationalPoints.map M.α.hom m) (B w) =
      (M.D.ω m : ℂ) • B (π m w) := by
    obtain ⟨v, rfl⟩ := D.ev_surjective w
    change π (rationalPoints.mapEquiv M.α m) (B (D.ev v)) = _
    rw [hB, map_smul, hτ, Separation.root_auto, ← Module.End.mul_apply, ← map_mul,
      Separation.originLevi, map_mul, Module.End.mul_apply, hA, map_smul, map_smul, hτ, map_smul, hB]
    have hω : M.D.ω m = X.D.ω (i₀ m) := by rw [L.measures.character]; rfl
    rw [hω]
    simp only [smul_smul]
    congr 1
    ring
  have hc (m : M₀) := twistedDistribution_pullback_of_intertwines M.D.dg π hπ B
    (rationalPoints.map M.α.hom) m (M.D.ω m : ℂ)
    (HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one M.D.reductive _) (hi m)
  exact Or.inr ⟨admissible_of_covariant L hX d hd hc, d, hc, he⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
