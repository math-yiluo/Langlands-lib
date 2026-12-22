import Langlands.Endoscopy.CoTempered.ArthurSection
import Langlands.Endoscopy.CoTempered.PacketValue
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral

/-! # Matching the common-Levi and Weyl normalizations on a packet line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel MeasureTheory MaximalReflection Filter _root_.Topology
open Langlands.Endoscopy.Classification

universe g r t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

namespace Series
variable (A : Series.{g,r,0} ℂ K) (w : Lift A.D A.D)
  [MeasurableSpace w.domain] (μ : Measure w.domain) (C : ArthurSection A.D w.pullback)
  (m κ : ℂ → ℂ) (U : Set ℂ)

/-- Compatibility of the line, measures and scalar factors where both integrals
converge. The Weyl multiplier is `m` and `κ` multiplies left translation. -/
structure MatchesArthur : Prop where
  compact : C.K = K.toSubgroup
  line : IsLine A.family C.direction
  measure : letI := C.measurable
            MeasurePreserving w.transports_pullback.quotient C.μ μ
  overlap : (U ∩ C.region).Nonempty
  factor : ∀ s ∈ U ∩ C.region, m s = κ s * C.factor s
  entire : AnalyticOnNhd ℂ κ Set.univ

variable {A w μ C m κ U}

namespace MatchesArthur
variable (H : A.MatchesArthur w μ C m κ U)

include H in
private theorem chart_height (f : (A.induced 0).Sec) (s : ℂ) (x : G) :
    (A.chart 0 s f).1.1 x = Complex.exp (s * C.height x) • f.1.1 x := by
  obtain ⟨p,k,rfl⟩ := A.iwasawa x
  have hk : (k : G) ∈ C.K := H.compact.symm ▸ k.property
  have he := C.value p ⟨k, hk⟩
  change C.height (p.val * k.val) = C.direction (A.D.split.projection p) at he
  erw [he, (A.chart 0 s f).1.2 p k.val, f.1.2 p k.val]
  let δ : ℂ := A.D.half.toMonoidHom p
  let a := A.D.split.projection p
  change δ • A.family s a ((A.chart 0 s f).1.1 k.val) =
    Complex.exp (s * C.direction a) • δ • A.family 0 a (f.1.1 k.val)
  rw [A.chart_eval, H.line s a]
  exact smul_comm δ (Complex.exp (s * C.direction a)) _

private def test (ℓ : SmoothDual A.A.representation) (s : ℂ) : SmoothDual (A.family s) :=
  OppositeIntertwiningDualAdjunction.twistDualFunctional (A := A.A)
    (A.χ s).val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν (A.χ s)) ℓ

include H in
set_option maxHeartbeats 1300000 in
private theorem compare_integral (f : (A.induced 0).Sec) (g : G)
    (ℓ : SmoothDual A.A.representation) (s : ℂ) (v : ℂ)
    (J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
    (hJ : w.Realizes (A.family s) μ J)
    (hv : C.Integral s (fun u => Complex.exp (s * C.height (u * (w.rep⁻¹ * g))) *
      ℓ.val (f.1.1 (u * (w.rep⁻¹ * g)))) v) :
    C.factor s * ℓ.val ((J (A.chart 0 s f)).1.1 g) = v := by
  let := C.measurable
  obtain ⟨a,ha,_,ev⟩ := hv
  obtain ⟨b,hb,hi⟩ := hJ (A.chart 0 s f) g
  have hm := H.measure
  have ht := (hi (test (A := A) ℓ s))
  have eq : a = fun q => ℓ.val (b (w.transports_pullback.quotient q)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ u =>
      rw [ha, Lift.Transports.quotient_mk, hb]
      change _ = ℓ.val ((A.chart 0 s f).1.1
        (w.rep⁻¹ * (w.rep * (u : G) * w.rep⁻¹) * g))
      rw [show w.rep⁻¹ * (w.rep * (u : G) * w.rep⁻¹) * g = (u : G) * (w.rep⁻¹ * g) by group,
        H.chart_height]
      exact (map_smul ℓ.val _ _).symm
  rw [eq] at ev
  refine Eq.trans (congrArg (C.factor s * ·) ?_) ev
  have hmeas : AEStronglyMeasurable (fun q => ℓ.val (b q)) μ := ht.1.aestronglyMeasurable
  rw [← hm.map_eq] at hmeas
  rw [← integral_map hm.measurable.aemeasurable hmeas, hm.map_eq]
  exact ht.2.symm

private theorem match_limit {a b : ℂ → ℂ} {V : Set ℂ}
    (ha : MeromorphicOn a Set.univ) (hb : MeromorphicOn b Set.univ)
    (hb₀ : AnalyticAt ℂ b 0) (ho : IsOpen V) (hn : V.Nonempty) (he : Set.EqOn a b V) :
    Tendsto a (𝓝[≠] 0) (𝓝 (b 0)) := by
  obtain ⟨s,hs⟩ := hn
  have htop : meromorphicOrderAt (a - b) s = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs)] with z hz
    exact sub_eq_zero.mpr (he hz)
  have hz := (ha.sub hb).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s) (Set.mem_univ 0) htop
  refine (hb₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with z heq
  exact (sub_eq_zero.mp heq).symm

include H in
set_option maxHeartbeats 1800000 in
/-- The normalized Weyl operator at zero is left translation of the regular
common-Levi value, with its scalar. -/
theorem value (hM : IsClosed (A.D.M : Set G))
    {R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))}
    {B : SameLeviFamily A.D.M (A.family 0)}
    (hn : Normalized K.toSubgroup w A.family μ (fun s => (m s)⁻¹) R Set.univ U)
    (hB : C.Regular (A.family 0) B) :
    R 0 = w.normalizedOperator (A.family 0) B (κ 0) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  apply smoothBidual_injective_of_compact_cofinal
    (StandardIntertwining.compactCofinal hM) A.A.representation A.A.isSmooth
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  let F := fun s => A.chart 0 s f
  have hf := A.flat_chart 0 f
  obtain ⟨a,ha,ha₀,he,hi⟩ := hB f (w.rep⁻¹ * g) (test (A := A) ℓ 0)
  have eq : Set.EqOn (coeff R F g ℓ.val) (κ * a) (U ∩ C.region) := by
    intro s hs
    obtain ⟨J,hJ,e⟩ := hn.integral s hs.1
    have hv := H.compare_integral f g ℓ s (a s) J hJ (hi s hs.2)
    have er := e (F s)
    rw [inv_inv] at er
    change ℓ.val ((R s (F s)).1.1 g) = κ s * a s
    rw [er, ← hv, ← mul_assoc, ← H.factor s hs]
    exact map_smul ℓ.val (m s) ((J (F s)).1.1 g)
  have ht := match_limit (hn.meromorphicOn _ hf g ℓ.val)
    (H.entire.meromorphicOn.mul ha.meromorphicOn)
    ((H.entire 0 (Set.mem_univ _)).mul ha₀) (hn.openRegion.inter C.isOpen) H.overlap eq
  have hv := hn.value _ hf g ℓ.val _ ht
  change ℓ.val ((R 0 (A.chart 0 0 f)).1.1 g) = κ 0 * a 0 at hv
  erw [A.chart_self 0 f, he] at hv
  exact hv.trans (map_smul ℓ.val (κ 0)
    (w.pullback.toParabolic.eval (A.family 0) (B A.D.toLevi w.pullback f) (w.rep⁻¹ * g))).symm

variable {N : Type g} [Group N] [TopologicalSpace N] {P : ParabolicModel G N}
  {V : Type t} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ N V} {v : P.Lift}

include H in
set_option maxHeartbeats 1800000 in
/-- In product coordinates it suffices to specify the left translation
formula at the identity for the packet operator. -/
theorem packetValue
    (L : LeviCoordinates (A.family 0) (A.modelLift w) σ v) (O : ParabolicModel.Operator σ v)
    (hM : IsClosed (A.D.M : Set G))
    {R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))}
    {B : SameLeviFamily A.D.M (A.family 0)}
    (hn : Normalized K.toSubgroup w A.family μ (fun s => (m s)⁻¹) R Set.univ U)
    (hB : C.Regular (A.family 0) B)
    (hO : ∀ f, (O.normalized (L.source f)).1.1 1 =
      κ 0 • L.value ((B A.D.toLevi w.pullback f).1.1 w.rep⁻¹))
    (f : (A.induced 0).Sec) (g : G) :
    L.value ((R 0 f).1.1 g) = (O.normalized (L.source f)).1.1 g := by
  have ho := hO ((A.induced 0).act g f)
  have hs : L.source ((A.induced 0).act g f) = P.ind σ g (L.source f) :=
    DFunLike.congr_fun (L.source.toIntertwiningMap.isIntertwining' g) f
  erw [hs, O.normalized.isIntertwining, (B A.D.toLevi w.pullback).isIntertwining] at ho
  change (O.normalized (L.source f)).1.1 (1 * g) =
    κ 0 • L.value ((B A.D.toLevi w.pullback f).1.1 (w.rep⁻¹ * g)) at ho
  rw [one_mul] at ho
  rw [H.value hM hn hB, ho]
  exact map_smul L.value (κ 0) ((B A.D.toLevi w.pullback f).1.1 (w.rep⁻¹ * g))

end MatchesArthur
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
