import Langlands.Endoscopy.CoTempered.PacketSeries
import Langlands.Endoscopy.CoTempered.MaximalValues
import Langlands.Endoscopy.CoTempered.SortedCharts
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.Representation.Plancherel.OppositeIntertwiningDualAdjunction
import Mathlib.Analysis.Meromorphic.NormalForm

/-! # The maximal packet value from scalar integrals at the identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification GenericIntertwining Plancherel
open MeasureTheory MaximalReflection Filter _root_.Topology

universe g r t

namespace LeviCoordinates
variable {G M N : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  {V : Type r} [AddCommGroup V] [Module ℂ V] {U : Type t} [AddCommGroup U] [Module ℂ U]
  {P : ParabolicModel G M} {Q : ParabolicModel G N}
  {π : Representation ℂ M V} {σ : Representation ℂ N U} {w : P.Lift} {u : Q.Lift}

theorem ofReindex_value (e : M ≃ₜ* N) (T : π.Equiv (σ.comp e.toMonoidHom))
    (h : Q = P.reindex e) (hw : u.rep = w.rep) (z : V) :
    (ofReindex e T h hw).value z = T z := by
  subst Q
  have heq : u = w.reindex e := lift_eq hw
  subst u
  rfl

end LeviCoordinates

namespace PacketSeries
variable {G M : Type g} [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
  [T2Space M] [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G}
  (P : ParabolicModel G M) (π : SmoothRep.{0,g,r} ℂ M) (D : Parameters P K) (w : P.Lift)

set_option maxHeartbeats 800000 in
theorem identification_value (z : π) : (identification P π D w).value z = z :=
  LeviCoordinates.ofReindex_value (coordinates P) (atZero P π D) (reindex P π D)
    (u := w) (w := (series P π D).modelLift (lift P w)) rfl z

/-- Multiply the original function at `p k` by the unramified twist
of the projection of `p`. -/
def flatValue (f : G → π) (s : ℂ) (x : G) : π :=
  ((D.χ s).val (P.project (D.iwasawa x).choose) : ℂ) • f x

set_option maxHeartbeats 1200000 in
theorem chart_flatValue (s : ℂ) (f : ((series P π D).induced 0).Sec) (x : G) :
    ((series P π D).chart 0 s f).1.1 x =
      flatValue P π D ((identification P π D w).source f).1.1 s x := by
  let A := series P π D
  let p := (D.iwasawa x).choose
  obtain ⟨k, hk⟩ := (D.iwasawa x).choose_spec
  have ht (z : ℂ) (v : π) : A.family z (A.D.split.projection p) v =
      ((D.χ z).val (P.project p) : ℂ) • π.representation (P.project p) v := by
    change ((D.χ z).val (fromLevi P ((split P).projection p)) : ℂ) •
      π.representation (fromLevi P ((split P).projection p)) v = _
    rw [projection, from_section]
  unfold flatValue
  have heval : ((identification P π D w).source f).1.1 x = f.1.1 x :=
    ((identification P π D w).eval f x).trans (identification_value P π D w _)
  rw [heval]
  change (A.chart 0 s f).1.1 x = ((D.χ s).val (P.project p) : ℂ) • f.1.1 x
  change x = (p : G) * (k : G) at hk
  erw [hk, (A.chart 0 s f).1.2 p k.val, f.1.2 p k.val]
  let δ : ℂ := A.D.half.toMonoidHom p
  change δ • A.family s (A.D.split.projection p) ((A.chart 0 s f).1.1 k.val) =
    ((D.χ s).val (P.project p) : ℂ) • δ • A.family 0 (A.D.split.projection p) (f.1.1 k.val)
  erw [A.chart_eval 0 s f k, ht, ht, D.zero]
  rw [show ((1 : unramifiedCharacters D.ν).val (P.project p) : ℂ) = 1 from rfl, one_smul]
  exact smul_comm δ ((D.χ s).val (P.project p) : ℂ) (π.representation (P.project p) (f.1.1 k.val))

variable [ms : MeasurableSpace (lift P w).domain] (μ : Measure (lift P w).domain)

/-- The raw coefficient written on the quotient for the packet representative. -/
def rawCoefficient (f : G → π) (ℓ : SmoothDual π.representation) (s : ℂ) : ℂ :=
  ∫ q : (lift P w).domain, ℓ.val (flatValue P π D f s (w.rep⁻¹ * (q.out : G))) ∂μ

set_option maxHeartbeats 1300000 in
theorem rawCoefficient_eq (s : ℂ) (f : ((series P π D).induced 0).Sec)
    (ℓ : SmoothDual π.representation)
    (J : ((series P π D).induced s).act.IntertwiningMap
      (((series P π D).translate (lift P w)).induced s).act)
    (hJ : (lift P w).Realizes ((series P π D).family s) μ J) :
    rawCoefficient P π D w μ ((identification P π D w).source f).1.1 ℓ s =
      ℓ.val ((J ((series P π D).chart 0 s f)).1.1 1) := by
  let A := series P π D
  let l : SmoothDual (A.family s) :=
    OppositeIntertwiningDualAdjunction.twistDualFunctional (A := A.A)
      (A.χ s).val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν (A.χ s))
        (smoothDualPullbackEquiv (coordinates P) π ℓ)
  obtain ⟨F, hF, hi⟩ := hJ (A.chart 0 s f) 1
  refine Eq.trans ?_ (hi l).2
  apply integral_congr_ae
  filter_upwards with q
  have e := hF q.out
  rw [Quotient.out_eq, mul_one] at e
  rw [e]
  exact congrArg ℓ.val (chart_flatValue P π D w s f _).symm

/-- The packet normalization in product coordinates. Only values of the
normalized scalar integral at the identity enter this condition. -/
def PacketNormalization (B : ParabolicModel.Operator π.representation w)
    (m : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ (f : Induction.SmoothFunctions P.P (Langlands.twist P.half.toMonoidHom
    (π.representation.comp P.project))) (ℓ : SmoothDual π.representation),
    ∃ a : ℂ → ℂ, MeromorphicOn a Set.univ ∧ MeromorphicNFAt a 0 ∧
      (∀ s ∈ U, a s = m s * rawCoefficient P π D w μ f.1.1 ℓ s) ∧
        a 0 = ℓ.val ((B.normalized f).1.1 1)

private theorem match_at_zero {a b : ℂ → ℂ} {U : Set ℂ} (hu : IsOpen U) (hne : U.Nonempty)
    (ha : MeromorphicOn a Set.univ) (hb : MeromorphicOn b Set.univ)
    (ha₀ : MeromorphicNFAt a 0) (hb₀ : AnalyticAt ℂ b 0) (h : Set.EqOn a b U) :
    a 0 = b 0 := by
  obtain ⟨z, hz⟩ := hne
  have he : a - b =ᶠ[𝓝[≠] z] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz)] with s hs
    exact sub_eq_zero.mpr (h hs)
  have ho := (ha.sub hb).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ z) (Set.mem_univ 0) (meromorphicOrderAt_eq_top_iff.mpr he)
  have h₀ : a =ᶠ[𝓝[≠] 0] b := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp ho] with s hs
    exact sub_eq_zero.mp hs
  exact ((ha₀.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hb₀.meromorphicNFAt).mp h₀).eq_of_nhds

variable (B : ParabolicModel.Operator π.representation w) {m : ℂ → ℂ} {U : Set ℂ}
  (R : ∀ s, ((series P π D).induced s).act.IntertwiningMap
      (((series P π D).translate (lift P w)).induced s).act)

set_option maxHeartbeats 1600000 in
theorem packetCoefficient
    (hB : PacketNormalization P π D w μ B m U)
    (hn : Normalized K.toSubgroup (lift P w) (series P π D).family μ (fun s => (m s)⁻¹) R Set.univ U)
    (hr : Charts.Holomorphic (series P π D).induced ((series P π D).translate (lift P w)).induced
      ((series P π D).chart 0) (((series P π D).translate (lift P w)).chart 0) R)
    (f : ((series P π D).induced 0).Sec) (ℓ : SmoothDual π.representation) :
    ℓ.val ((R 0 f).1.1 1) =
      ℓ.val ((B.normalized ((identification P π D w).source f)).1.1 1) := by
  let A := series P π D
  let C := A.translate (lift P w)
  let b : ℂ → ℂ := fun s => ℓ.val ((R s (A.chart 0 s f)).1.1 1)
  have hb : MeromorphicOn b Set.univ := hn.meromorphicOn _ (A.flat_chart 0 f) 1 ℓ.val
  have hb₀ : AnalyticAt ℂ b 0 :=
    (A.holomorphic_iff C R).mp hr _ (A.flat_chart 0 f) (ℓ.val.comp (LinearMap.proj (1 : K)))
  obtain ⟨a, ha, ha₀, he, hz⟩ := hB ((identification P π D w).source f) ℓ
  have heq : Set.EqOn a b U := by
    intro s hs
    obtain ⟨J, hJ, e⟩ := hn.integral s hs
    rw [he s hs, rawCoefficient_eq P π D w μ s f ℓ J hJ]
    let v := A.chart 0 s f
    have hR : R s v = m s • J v := by
      have h := e v
      rw [inv_inv] at h
      exact h
    change m s * ℓ.val ((J v).1.1 1) = ℓ.val ((R s v).1.1 1)
    rw [hR]
    exact (map_smul ℓ.val (m s) ((J v).1.1 1)).symm
  have hv : b 0 = ℓ.val ((R 0 f).1.1 1) := by
    exact congrArg (fun v => ℓ.val ((R 0 v).1.1 1)) (A.chart_self 0 f)
  exact hv.symm.trans ((match_at_zero hn.openRegion hn.nonempty ha hb ha₀ hb₀ heq).symm.trans hz)

variable [LocallyCompactSpace M] [IsTopologicalGroup M]

include P in
omit [LocallyCompactSpace G] [T2Space M] in
private theorem compact_cofinal (J : OpenSubgroup M) :
    ∃ L : OpenSubgroup M, IsCompact (L : Set M) ∧ L ≤ J := by
  obtain ⟨C, hC, hc⟩ := exists_compact_mem_nhds (1 : M)
  have hn : P.project ⁻¹' (C ∩ (J : Set M)) ∈ 𝓝 (1 : P.P) := by
    apply P.contProject.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact inter_mem hc J.mem_nhds_one
  rw [nhds_subtype_eq_comap] at hn
  obtain ⟨V, hv, hs⟩ := mem_comap.mp hn
  obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean V hv
  let L := N.comap (P.P.subtype.comp P.lift) (continuous_subtype_val.comp P.contLift)
  have hL : (L : Set M) ⊆ C ∩ (J : Set M) := by
    intro m hm
    have hv' : P.lift m ∈ Subtype.val ⁻¹' V := hN hm
    have h : P.project (P.lift m) ∈ C ∩ (J : Set M) := hs hv'
    rwa [P.section_eq] at h
  exact ⟨L, hC.of_isClosed_subset L.isClosed (hL.trans Set.inter_subset_left), fun _ hx => (hL hx).2⟩

set_option maxHeartbeats 1800000 in
/-- The specialization of the maximal integral gives the packet map in
compact coordinates. Equivariance extends the identity test to every argument. -/
theorem packetValue
    (hB : PacketNormalization P π D w μ B m U)
    (hn : Normalized K.toSubgroup (lift P w) (series P π D).family μ (fun s => (m s)⁻¹) R Set.univ U)
    (hr : Charts.Holomorphic (series P π D).induced ((series P π D).translate (lift P w)).induced
      ((series P π D).chart 0) (((series P π D).translate (lift P w)).chart 0) R)
    (f : ((series P π D).induced 0).Sec) (g : G) :
    (identification P π D w).value ((R 0 f).1.1 g) =
      (B.normalized ((identification P π D w).source f)).1.1 g := by
  refine (identification_value P π D w _).trans ?_
  apply smoothBidual_injective_of_compact_cofinal (compact_cofinal P) π.representation π.isSmooth
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  let A := series P π D
  let L := identification P π D w
  have h := packetCoefficient P π D w μ B R hB hn hr ((A.induced 0).act g f) ℓ
  have hs : L.source ((A.induced 0).act g f) = P.ind π.representation g (L.source f) :=
    DFunLike.congr_fun (L.source.toIntertwiningMap.isIntertwining' g) f
  erw [(R 0).isIntertwining, hs, B.normalized.isIntertwining] at h
  change ℓ.val ((R 0 f).1.1 (1 * g)) = ℓ.val ((B.normalized (L.source f)).1.1 (1 * g)) at h
  rw [one_mul] at h
  exact h

section
open Parameter
universe u v i o a
variable {W : Type u} [Group W] [TopologicalSpace W] {k : Option (Quadratic W)}
  {T : PacketTable.{u,v,a,i,g,r,o} k} {x : Key k} {H X : LocalGroup.{g}}
  [NonarchimedeanGroup H.X] {τ : LocalGroup.Irr.{g,r} X}
  (A : PairedExtension.Model T x H X τ) {U₀ : OpenSubgroup H.X}
  (E : Parameters A.P U₀) (c : (T.packet x).Support)
  [ms₀ : MeasurableSpace (maximalLift A E c).domain] (ν : Measure (maximalLift A E c).domain)
  (F : ∀ s, ((maximal A E c).induced s).act.IntertwiningMap
    (((maximal A E c).translate (maximalLift A E c)).induced s).act)

set_option maxHeartbeats 1800000 in
theorem maximalValue
    (hA : PacketNormalization (ms := ms₀) A.P (SmoothRep.of (PairedExtension.levi T x τ c) (A.adm c).1)
      E A.w ν (A.op c) m U)
    (hn : Normalized U₀.toSubgroup (maximalLift A E c) (maximal A E c).family ν
      (fun s => (m s)⁻¹) F Set.univ U)
    (hr : Charts.Holomorphic (maximal A E c).induced
      ((maximal A E c).translate (maximalLift A E c)).induced ((maximal A E c).chart 0)
      (((maximal A E c).translate (maximalLift A E c)).chart 0) F)
    (f : ((maximal A E c).induced 0).Sec) (k : U₀) :
    (maximalCoordinates A E c).value ((F 0 f).1.1 k.val) =
      ((A.op c).normalized ((maximalCoordinates A E c).source f)).1.1 k.val :=
  packetValue (ms := ms₀) A.P (SmoothRep.of (PairedExtension.levi T x τ c) (A.adm c).1)
    E A.w ν (A.op c) F hA hn hr f k.val

end
end PacketSeries
end Langlands.Endoscopy.CoTempered.MainDiagram
