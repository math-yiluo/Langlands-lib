import Langlands.Endoscopy.CoTempered.ReflectedDenominators
import Langlands.Endoscopy.CoTempered.PointIntegralBridgeProof
import Langlands.Endoscopy.CoTempered.MaximalValuesProof
import Langlands.Endoscopy.CoTempered.ArthurMultipliers
import Langlands.Representation.Plancherel.CompactInductionPolynomialAction

/-! # From the identity integral to compact denominators on the full group -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter _root_.Topology
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection Plancherel Plancherel.StandardIntertwining Aubert.General
open Induction

universe g r u v₀ i j

namespace ReflectionMeasure

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

private theorem pull {S : Type i} {T : Type j} [MeasurableSpace S] [MeasurableSpace T]
    {M : Type g} [Group M] [TopologicalSpace M] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} {q : Measure S} {ν : Measure T} {e : S → T}
    (he : MeasurePreserving e q ν) {F : T → V} {v : V}
    (ht : HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π ν F v) :
    HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π q (fun x => F (e x)) v := by
  intro l
  refine ⟨he.integrable_comp_of_integrable (ht l).1, ?_⟩
  have hm : AEStronglyMeasurable (fun x => l.val (F x)) (Measure.map e q) := by
    rw [he.map_eq]
    exact (ht l).1.aestronglyMeasurable
  rw [← integral_map he.measurable.aemeasurable hm, he.map_eq]
  exact (ht l).2

section
variable {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] {D : Parabolic X} (w : Lift D D)
  [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
  {ν : Measure (WeylQuotient D.N w.pullback.N 1)}

private theorem covariant [T2Space X] (hm : ReflectionMeasure D w ν)
    (hM : IsClosed (D.M : Set X)) (π : SmoothRep.{0,g,r} ℂ D.M)
    (f : D.sections π.representation) (F : X → π)
    (hF : ∀ x, HasWeylIntegral π.representation D.N w.pullback.N 1 ν f.1.1 x (F x)) :
    ∀ (p : w.pullback.P) (x : X), F ((p : X) * x) =
      inducingRepresentation w.pullback.split w.pullback.closed π p (F x) := by
  obtain ⟨hδ,hδ',ms,b,ms',b',mq,bq,q,μU,μI,h₁,h₂,h₃,h₄,h₅,h₆,hsq,hq,e,he,hem⟩ := hm
  let f' := normalizedInductionLeviEquiv D.split D.closed hδ π f
  have hi : HasIntegral D.split D.closed w.pullback.N π q f' F := by
    intro x
    obtain ⟨G,hG,ht⟩ := hF x
    have hh : integrand D.split D.closed w.pullback.N π x f' = fun t => G (e t) := by
      funext t
      induction t using Quotient.inductionOn with
      | h y =>
        rw [hem,hG,inv_one,one_mul]
        rfl
    rw [hh]
    exact pull he ht
  let a : domain D.split D.closed w.pullback.N π q :=
    ⟨f', (mem_domain D.split D.closed w.pullback.N π q f').mpr ⟨F, hi⟩⟩
  have h := operator_target_covariant D.split D.closed w.pullback.split w.pullback.closed π
    q μU μI hq hM hsq a
  rw [operator_eq D.split D.closed w.pullback.N π q hM a hi] at h
  exact (normalized_covariant_iff_levi w.pullback.split w.pullback.closed hδ' π F).mpr h

private theorem weyl [BorelSpace (WeylQuotient D.N w.pullback.N 1)]
    [MeasurableSpace w.domain] [BorelSpace w.domain] {ρ : Measure w.domain}
    (hm : MeasurePreserving w.transports_pullback.quotient ν ρ)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ D.M V}
    {J : (D.ind π).IntertwiningMap (w.pullback.toParabolic.ind π)}
    (hJ : D.toLevi.Realizes w.pullback π ν J) :
    w.Realizes π ρ ((w.transports_pullback.left π 1).comp J) := by
  intro f x
  obtain ⟨G,hG,ht⟩ := hJ f (w.rep⁻¹ * x)
  let e := w.transports_pullback.quotient
  have hrev : MeasurePreserving e.symm ρ ν := MeasurePreserving.symm e.toMeasurableEquiv hm
  change HasWeylIntegral _ _ _ _ _ _ _ ((1 : ℂ) • w.pullback.toParabolic.eval π (J f) (w.rep⁻¹ * x))
  rw [one_smul]
  refine ⟨_, ?_, pull hrev ht⟩
  intro y
  let z : w.pullback.N := ⟨w.rep⁻¹ * y * w.rep,
    (w.transports_pullback.radical _).mpr (by simp [mul_assoc])⟩
  have hz : e (Quotient.mk _ z) = Quotient.mk _ y := by
    rw [show e = w.transports_pullback.quotient from rfl, Lift.Transports.quotient_mk]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    simp [z,mul_assoc]
  change G (e.symm (Quotient.mk _ y)) = _
  rw [← hz, Homeomorph.symm_apply_apply,hG]
  simp [z,mul_assoc]
end

section
variable {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] {K : OpenSubgroup X} (A : Series.{g,r,0} ℂ K)
  {a : A.D.M → ℝ}
  (L : ℂ → CompactInductionPicture A.D.split K A.A →ₗ[ℂ] A.A)

private def value (s : ℂ) (x : X) : (A.induced s).Sec →ₗ[ℂ] A.A :=
  (L s).comp ((A.picture s).toLinearMap.comp ((A.induced s).act x))

private theorem value_mul (s : ℂ) (x y : X) (f : (A.induced s).Sec) :
    value A L s (x * y) f = value A L s x ((A.induced s).act y f) := by
  unfold value
  rw [map_mul]
  rfl

private theorem value_entire (ha : IsLine A.family a)
    (hδ : IsUnimodularModulus A.D.N A.D.closed)
    (hL : ∀ f (l : Module.Dual ℂ A.A), AnalyticOnNhd ℂ (fun s => l (L s f)) Set.univ)
    (x : X) (f : (A.induced 0).Sec) (l : Module.Dual ℂ A.A) :
    AnalyticOnNhd ℂ (fun s => l (value A L s x (A.chart 0 s f))) Set.univ := by
  rcases subsingleton_or_nontrivial A.A with ht | ht
  · have he (s : ℂ) : value A L s x (A.chart 0 s f) = 0 := Subsingleton.elim _ _
    simp only [he,map_zero]
    exact analyticOnNhd_const
  have hχ (m : A.D.M) : AnalyticOnNhd ℂ (fun s => ((A.χ s).val m : ℂ)) Set.univ := by
    obtain ⟨v,hv⟩ := exists_ne (0 : A.A)
    have hne : A.A.representation m v ≠ 0 := by
      intro he
      apply hv
      have h := congrArg (A.A.representation m⁻¹) he
      simpa only [← Module.End.mul_apply, ← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
        map_zero] using h
    have h (s : ℂ) : ((A.χ s).val m : ℂ) = Complex.exp (s * a m) * ((A.χ 0).val m : ℂ) := by
      apply smul_left_injective ℂ hne
      dsimp only
      rw [mul_smul]
      exact LinearMap.congr_fun (ha s m) v
    rw [funext h]
    exact (analyticOnNhd_id.mul analyticOnNhd_const).cexp.mul analyticOnNhd_const
  obtain ⟨n,b,v,hv⟩ := isPolynomialOperatorOn_compactTranslate A.D.split A.D.closed hδ K A.closed
    A.compact A.iwasawa A.ν A.continuous A.projection A.A x Set.univ (A.picture 0 f)
  have he (s : ℂ) : A.picture s ((A.induced s).act x (A.chart 0 s f)) =
      ∑ i, (b i).val (A.χ s) • v i := by
    exact hv ⟨A.χ s,trivial⟩
  change AnalyticOnNhd ℂ (fun s => l (L s (A.picture s ((A.induced s).act x (A.chart 0 s f))))) Set.univ
  simp only [he,
    _root_.map_sum,map_smul,smul_eq_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (PointIntegral.regular A.χ hχ (b i)).mul (hL (v i) l)

variable (w : Lift A.D A.D) [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
  {ν : Measure (WeylQuotient A.D.N w.pullback.N 1)}
  {C : ℝ} {d : ℂ → ℂ}

private theorem at_point (hi : ∀ s : ℂ, C < s.re → ∀ f : (A.induced s).Sec,
      HasWeylIntegral (A.family s) A.D.N w.pullback.N 1 ν f.1.1 1
        ((d s)⁻¹ • L s (A.picture s f)))
    (s : ℂ) (hs : C < s.re) (f : (A.induced s).Sec) (x : X) :
    HasWeylIntegral (A.family s) A.D.N w.pullback.N 1 ν f.1.1 x
      ((d s)⁻¹ • value A L s x f) := by
  obtain ⟨G,hG,ht⟩ := hi s hs ((A.induced s).act x f)
  refine ⟨G, ?_, ht⟩
  intro y
  rw [hG,mul_one]
  rfl

private theorem value_covariant [T2Space X] (hm : ReflectionMeasure A.D w ν)
    (hM : IsClosed (A.D.M : Set X)) (ha : IsLine A.family a)
    (hL : ∀ f (l : Module.Dual ℂ A.A), AnalyticOnNhd ℂ (fun s => l (L s f)) Set.univ)
    (hn : ∀ s : ℂ, C < s.re → d s ≠ 0)
    (hi : ∀ s : ℂ, C < s.re → ∀ f : (A.induced s).Sec,
      HasWeylIntegral (A.family s) A.D.N w.pullback.N 1 ν f.1.1 1
        ((d s)⁻¹ • L s (A.picture s f)))
    (s : ℂ) (f : (A.induced s).Sec) (p : w.pullback.P) (x : X) :
    value A L s ((p : X) * x) f =
      inducingRepresentation w.pullback.split w.pullback.closed (A.twisted s) p (value A L s x f) := by
  let z := A.chart s 0 f
  have hzs : A.chart 0 s z = f := by
    change (A.picture s).toLinearEquiv.symm ((A.picture 0).toLinearEquiv
      ((A.picture 0).toLinearEquiv.symm ((A.picture s).toLinearEquiv f))) = f
    rw [LinearEquiv.apply_symm_apply]
    exact (A.picture s).toLinearEquiv.symm_apply_apply f
  let T := fun t => inducingRepresentation w.pullback.split w.pullback.closed (A.twisted t) p
  have hT (t : ℂ) : T t = Complex.exp (t * a (w.pullback.split.projection p)) • T 0 := by
    change (w.pullback.toParabolic.half.toMonoidHom p : ℂ) • A.family t (w.pullback.split.projection p) =
      Complex.exp (t * a (w.pullback.split.projection p)) • ((w.pullback.toParabolic.half.toMonoidHom p : ℂ) • A.family 0 (w.pullback.split.projection p))
    rw [ha t, smul_comm]
  have h := PointIntegral.extend (value_entire A L ha hm.1 hL ((p : X) * x) z)
    (g := fun t => T t (value A L t x (A.chart 0 t z))) (by
      intro l
      have he (t : ℂ) : l (T t (value A L t x (A.chart 0 t z))) =
          Complex.exp (t * a (w.pullback.split.projection p)) *
            l (T 0 (value A L t x (A.chart 0 t z))) := by
        rw [hT t, LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [funext he]
      exact (analyticOnNhd_id.mul analyticOnNhd_const).cexp.mul
        (value_entire A L ha hm.1 hL x z (l.comp (T 0)))) C (by
      intro t ht
      apply smul_right_injective A.A (inv_ne_zero (hn t ht))
      dsimp only
      rw [← map_smul (T t)]
      exact covariant w hm hM (A.twisted t) (A.chart 0 t z)
        (fun y => (d t)⁻¹ • value A L t y (A.chart 0 t z))
        (at_point A L w hi t ht (A.chart 0 t z)) p x) s
  rw [hzs] at h
  exact h

omit [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)] in
private theorem bundle (s : ℂ) (c : ℂ)
    (hc : ∀ (f : (A.induced s).Sec) (p : w.pullback.P) (x : X),
      value A L s ((p : X) * x) f =
        inducingRepresentation w.pullback.split w.pullback.closed (A.twisted s) p (value A L s x f)) :
    ∃ J : (A.induced s).act.IntertwiningMap (w.pullback.toParabolic.ind (A.family s)),
      ∀ f x, (J f).1.1 x = c • value A L s x f := by
  have hex (f : (A.induced s).Sec) : ∃ v : w.pullback.toParabolic.sections (A.family s),
      ∀ x, v.1.1 x = c • value A L s x f := by
    obtain ⟨H,hH⟩ := smoothInduced_smooth A.D.P
      (inducingRepresentation A.D.split A.D.closed (A.twisted s)) f
    refine ⟨smoothFunctionOf w.pullback.P
      (inducingRepresentation w.pullback.split w.pullback.closed (A.twisted s))
      (fun x => c • value A L s x f) ?_ H ?_, fun _ => rfl⟩
    · intro p x
      rw [hc, map_smul]
    · intro k x
      have hk : (A.induced s).act k.val f = f := hH k
      rw [value_mul, hk]
  choose T hT using hex
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, isIntertwining' := ?_ }, hT⟩
  · intro f g
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (T (f+g)).1.1 x = (T f).1.1 x + (T g).1.1 x
    rw [hT, hT, hT, map_add, smul_add]
  · intro b f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (T (b • f)).1.1 x = b • (T f).1.1 x
    rw [hT, hT, map_smul, smul_comm]
  · intro y
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (T ((A.induced s).act y f)).1.1 x = (T f).1.1 (x * y)
    rw [hT, hT, value_mul]
end
end ReflectionMeasure

private theorem nonzero_product {d b : ℂ → ℂ}
    (hd : AnalyticOnNhd ℂ d Set.univ) (hn : ∃ s, d s ≠ 0)
    (hb : AnalyticOnNhd ℂ b Set.univ) (hm : ∃ s, b s ≠ 0) : ∃ s, d s * b s ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hm
  by_contra! h
  apply hy
  apply hb.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ x) _ (Set.mem_univ y)
  filter_upwards [(hd x trivial).continuousAt.eventually_ne hx] with s hs
  exact (mul_eq_zero.mp (h s)).resolve_left hs

theorem EntireQuotient.mul {m n : ℂ → ℂ} (hm : EntireQuotient m) (hn : EntireQuotient n) :
    EntireQuotient (fun s => m s * n s) := by
  obtain ⟨d,b,hd,hnd,hb,he⟩ := hm
  obtain ⟨e,c,he',hne,hc,hf⟩ := hn
  refine ⟨_,_,hd.mul he',nonzero_product hd hnd he' hne,hb.mul hc,?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs
  rw [← he s h₁, ← hf s h₂, mul_mul_mul_comm]

namespace ReflectionMeasure
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {X : Type g} [Group X] [TopologicalSpace X] [LocallyCompactSpace X]
  [NonarchimedeanGroup X] {K : OpenSubgroup X} (A : Series.{g,r,0} ℂ K) (w : Lift A.D A.D)

private theorem clear {a : A.D.M → ℝ} (ha : IsLine A.family a)
    (hδ : IsUnimodularModulus A.D.N A.D.closed)
    {C : ℝ} {d : ℂ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (hn : ∀ s : ℂ, C < s.re → d s ≠ 0)
    (L : ℂ → CompactInductionPicture A.D.split K A.A →ₗ[ℂ] A.A)
    (hL : ∀ f (l : Module.Dual ℂ A.A), AnalyticOnNhd ℂ (fun s => l (L s f)) Set.univ)
    {m : ℂ → ℂ} (hm : EntireQuotient m)
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act)
    (hR : ∀ s f x, (R s f).1.1 x = m s • (d s)⁻¹ • value A L s (w.rep⁻¹ * x) f) :
    A.ClearedValues (A.translate w) R := by
  obtain ⟨b,c,hb,hb',hc,he⟩ := hm
  have hd' : ∃ s, d s ≠ 0 := ⟨C+1,hn _ (by simp)⟩
  refine ⟨_,hd.mul hb,nonzero_product hd hd' hb hb',?_⟩
  intro f k l
  change Module.Dual ℂ A.A at l
  refine ⟨_,hc.mul (value_entire A L ha hδ hL (w.rep⁻¹ * k.val) f l),?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hs
  rw [hR]
  have h (v : A.A) : d s * b s * l (m s • (d s)⁻¹ • v) = c s * l v := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← he s h₂]
    field_simp
  exact h (value A L s (w.rep⁻¹ * k.val) (A.chart 0 s f))

private theorem entry {M : Subgroup X} {V : Type r} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ M V} (Q Q' : LeviParabolic M)
    (J : (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)) :
    ∃ B : SameLeviFamily M π, B Q Q' = J := by
  classical
  refine ⟨Pi.single Q (Pi.single Q' J), ?_⟩
  rw [Pi.single_eq_same,Pi.single_eq_same]

end ReflectionMeasure

open ReflectionMeasure

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4000 in
theorem reflectedDenominators : ReflectedDenominatorsStatement.{g,r,u,v₀} := by
  intro X _ _ _ _ _ K A ls ε hw w _ _ _ _ ρ ν a m mA κ hM hν ha hp hm hm' hA hκ
  obtain ⟨C,d,L,hd,hn,hL,hi⟩ := pointIntegralBridge.{g,r,u,v₀} A w ν hp
  choose J hJ using fun s => bundle A L w s (d s)⁻¹
    (value_covariant A L w hm hM ha hL hn hi s)
  have hsame (s : ℂ) (hs : C < s.re) : A.D.toLevi.Realizes w.pullback (A.family s) ν (J s) := by
    intro f x
    change HasWeylIntegral _ _ _ _ _ _ _ ((J s f).1.1 x)
    erw [hJ]
    exact at_point A L w hi s hs f x
  let W := fun s => (w.transports_pullback.left (A.family s) 1).comp (J s)
  let R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act :=
    fun s => m s • W s
  choose B hB using fun s => entry (π := A.family s) A.D.toLevi w.pullback (mA s • J s)
  let N := fun s => w.normalizedOperator (A.family s) (B s) (κ s)
  have hR : A.ClearedValues (A.translate w) R := by
    apply ReflectionMeasure.clear A w ha hm.1 hd hn L hL hm'
    intro s f x
    change m s • (1 : ℂ) • (J s f).1.1 (w.rep⁻¹ * x) = _
    rw [one_smul,hJ]
  have hN : A.ClearedValues (A.translate w) N := by
    apply ReflectionMeasure.clear A w ha hm.1 hd hn L hL (hκ.mul hA)
    intro s f x
    change κ s • (B s A.D.toLevi w.pullback f).1.1 (w.rep⁻¹ * x) = _
    rw [hB]
    change κ s • mA s • (J s f).1.1 (w.rep⁻¹ * x) = _
    rw [hJ,mul_smul]
  have hr := A.clearedCoefficients w a R ha hR
  have hb := A.clearedCoefficients w a N ha hN
  refine ⟨C,R,B,hR,hN,?_,hr.1,hb.1,?_⟩
  · intro U _ _ hU
    refine ⟨fun s hs => ⟨W s,weyl w hν (hsame s (hU hs)),fun _ => rfl⟩,
      fun s hs => ⟨J s,hsame s (hU hs),?_⟩⟩
    intro f
    rw [hB]
    rfl
  · filter_upwards [hr.2,hb.2] with s h₁ h₂ f hf x l
    exact ⟨h₁ f hf x l,h₂ f hf x l⟩

section
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

/-- The graded reflection multipliers qualify directly from their scalar theorem. -/
theorem gradedEntireQuotients (h : ArthurMultipliersStatement.{u})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n d : ℕ} {ψ : AdditiveCharacter F (baseExtension F)}
    (μ : SelfDualMeasure F (baseExtension F) ψ)
    (X : ARep nonarchimedean (weilSubgroup F E) m)
    (Y : LRep nonarchimedean (weilSubgroup F E) n)
    (T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
    (I : InversionFields ψ) :
    EntireQuotient (gradedMultiplier μ X Y T I) ∧ EntireQuotient (arthurSameLevi μ X Y T) ∧
      EntireQuotient (arthurLeft μ X Y T I) := by
  obtain ⟨_,hk,_,D,P,Q,hD,hP,hQ,⟨t,ht,_⟩,he⟩ := h μ X Y T I
  refine ⟨⟨D,P,hD,⟨t,ht⟩,hP,?_⟩,⟨D,Q,hD,⟨t,ht⟩,hQ,?_⟩,
    ⟨fun _ => 1,_,analyticOnNhd_const,⟨0,one_ne_zero⟩,hk,fun _ _ => one_mul _⟩⟩
  · intro s hs
    rw [(he s).1, mul_div_cancel₀ _ hs]
  · intro s hs
    rw [(he s).2, mul_div_cancel₀ _ hs]
end
end Langlands.Endoscopy.CoTempered.MainDiagram
