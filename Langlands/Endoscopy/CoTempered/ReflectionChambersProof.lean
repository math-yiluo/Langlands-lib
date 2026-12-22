import Langlands.Endoscopy.CoTempered.ReflectionChambers
import Langlands.Endoscopy.CoTempered.ReflectedDenominatorsProof
import Langlands.Endoscopy.CoTempered.ArthurMultipliersProof
import Langlands.Endoscopy.CoTempered.CompactSpecializationProof
import Langlands.Endoscopy.GenericIntertwining.WeylDecompositionProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.LiteralInverse
open GenericIntertwining MeasureTheory ReflectionAdjoint MaximalReflection
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Filter _root_.Topology
open scoped ComplexConjugate

universe u g r v t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)

omit [LocallyCompactSpace G] in
theorem line_flip (a : A.D.M → ℝ) (ha : IsLine A.family a) :
    IsLine (flipLine A).family (fun m => -a m) := by
  intro s m
  change A.family (-s) m = Complex.exp (s * ((-a m : ℝ) : ℂ)) • A.family (-0) m
  rw [neg_zero, ha (-s) m, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem unflip (P : ℂ → Type*) (x : ∀ s : ℂ, P (-s)) :
    ∃ y : ∀ s, P s, (fun s => y (-s)) = x :=
  (Equiv.piCongrLeft P (Equiv.neg ℂ)).symm.surjective x

theorem cleared_flip (Y : Series.{g,r,0} ℂ K)
    (R : ∀ s, (A.induced s).act.IntertwiningMap (Y.induced s).act)
    (h : (flipLine A).ClearedValues (flipLine Y) (fun s => R (-s))) :
    A.ClearedValues Y R := by
  obtain ⟨d, hd, ⟨t, ht⟩, hc⟩ := h
  have hn : AnalyticOnNhd ℂ (fun s : ℂ => -s) Set.univ := fun _ _ => analyticAt_id.neg
  refine ⟨fun s => d (-s), hd.comp hn (Set.mapsTo_univ _ _), ⟨-t, by simpa⟩, ?_⟩
  intro f k ω
  obtain ⟨b, hb, he⟩ := hc (A.chart 0 (-0) f) k ω
  refine ⟨fun s => b (-s), hb.comp hn (Set.mapsTo_univ _ _), ?_⟩
  intro s hs
  have eq := he (-s) hs
  change d (-s) * ω ((R (- -s) (A.chart (-0) (- -s) (A.chart 0 (-0) f))).1.1 k.val) = b (-s) at eq
  rw [neg_neg, neg_zero, A.chart_self] at eq
  exact eq

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem as_lift (x : Lift A.D A.D) :
    ∃ (ls ε : G) (h : ∀ g : G, g ∈ A.D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ A.D.M),
      x = titsLift A.D ls ε h := by
  refine ⟨x.rep, 1, by simpa using x.carries, ?_⟩
  cases x
  simp [titsLift]

private theorem mul_unit {m : ℂ → ℂ} (h : EntireQuotient m) (ζ : ℂˣ) :
    EntireQuotient (fun s => (ζ : ℂ) * m s) := by
  obtain ⟨d,b,hd,hn,hb,he⟩ := h
  refine ⟨d,fun s => (ζ : ℂ) * b s,hd,hn,fun s hs => analyticAt_const.mul (hb s hs),?_⟩
  intro s hs
  rw [mul_left_comm, he s hs]

section
variable (x : Lift A.D A.D) [MeasurableSpace x.domain]
    [MeasurableSpace (WeylQuotient A.D.N x.pullback.N 1)]
    (ρ : Measure x.domain) (ν : Measure (WeylQuotient A.D.N x.pullback.N 1))

set_option maxHeartbeats 3000000 in
private theorem compare_entry (U : Set ℂ) (m mA κ : ℂ → ℂ)
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act)
    (hM : IsClosed (A.D.M : Set G)) (hν : MeasurePreserving x.transports_pullback.quotient ν ρ)
    (he : ∀ s, m s = κ s * mA s)
    (hR : A.ClearedValues (A.translate x) R)
    (hJ : ∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))),
      x.Realizes (A.family s) ρ J ∧ ∀ f, R s f = m s • J f)
    (hB : ∃ B, Entry A x ν U mA κ B) : Chamber A x ρ ν U m mA κ R := by
  refine ⟨hR,hJ,hB,?_⟩
  rintro B ⟨hN,V,ho,hn,hsub,hV⟩
  refine (compactSpecialization A (A.translate x) R hR).1 _ V hN ho hn ?_
  intro s hs
  obtain ⟨J,h,hf⟩ := hJ s (hsub hs)
  obtain ⟨J',h',hg⟩ := hV s hs
  have hd := weylDecomposition x x.pullback x.transports_pullback (A.family s)
    hM (A.twisted s).isSmooth ρ _ hν J J' h h'
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_)
  have hf' : J f = x.transports_pullback.left (A.family s) 1 (J' f) := by rw [hd]; rfl
  change R s f = x.transports_pullback.left (A.family s) (κ s) (B s A.D.toLevi x.pullback f)
  rw [hf, hf', he]
  erw [hg f]
  simp only [Lift.Transports.left, one_smul]
  exact (smul_smul _ _ _).symm.trans (congrArg (_ • ·) (map_smul _ _ _).symm)

variable [T2Space G] [BorelSpace x.domain] [BorelSpace (WeylQuotient A.D.N x.pullback.N 1)]

set_option maxHeartbeats 3500000 in
private theorem raw (a : A.D.M → ℝ) (m mA κ : ℂ → ℂ) (hM : IsClosed (A.D.M : Set G))
    (hν : MeasurePreserving x.transports_pullback.quotient ν ρ)
    (ha : IsLine A.family a) (hp : PointPresentation.{g,r,v,t} A x ν)
    (hm : ReflectionMeasure A.D x ν) (h₁ : EntireQuotient m) (h₂ : EntireQuotient mA)
    (h₃ : EntireQuotient κ) :
    ∃ (c : ℝ) (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act)
      (B : ∀ s, SameLeviFamily A.D.M (A.family s)),
      A.ClearedValues (A.translate x) R ∧
      A.ClearedValues (A.translate x) (fun s => x.normalizedOperator (A.family s) (B s) (κ s)) ∧
      (∀ s : ℂ, c < s.re → ∃ J : (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (x.act (A.family s))),
        x.Realizes (A.family s) ρ J ∧ ∀ f, R s f = m s • J f) ∧
      ∀ s : ℂ, c < s.re → ∃ J : (A.D.ind (A.family s)).IntertwiningMap
          (x.pullback.toParabolic.ind (A.family s)),
        A.D.toLevi.Realizes x.pullback (A.family s) ν J ∧
          ∀ f, B s A.D.toLevi x.pullback f = mA s • J f := by
  obtain ⟨ls, ε, hw, rfl⟩ := as_lift A x
  obtain ⟨c,R,B,hR,hN,hU,_⟩ := reflectedDenominators A ls ε hw ρ ν a m mA κ hM hν ha hp hm h₁ h₂ h₃
  refine ⟨c,R,B,hR,hN,?_⟩
  apply hU {s | c < s.re} (isOpen_lt continuous_const Complex.continuous_re) _ (Set.Subset.refl _)
  exact ⟨(c : ℂ) + 1, by simp⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
  (C : ArthurBlock F) (I : InversionFields ψ) (ζ : ℂˣ)

set_option maxHeartbeats 3200000 in
private theorem forward (a : A.D.M → ℝ) (hM : IsClosed (A.D.M : Set G))
    (hν : MeasurePreserving x.transports_pullback.quotient ν ρ)
    (ha : IsLine A.family a) (hp : PointPresentation.{g,r,v,t} A x ν)
    (hm : ReflectionMeasure A.D x ν) :
    ∃ c : ℝ, ∃ R, Chamber A x ρ ν {s | c < s.re} (C.multiplier μ I)
      (arthurSameLevi μ C.X C.Y C.T) (C.left μ I) R := by
  obtain ⟨h₁,h₂,h₃⟩ := gradedEntireQuotients arthurMultipliers μ C.X C.Y C.T I
  obtain ⟨c,R,B,hR,hN,hJ,hB⟩ := raw A x ρ ν a _ _ _ hM hν ha hp hm h₁ h₂ h₃
  have ho : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ⟨c,R,compare_entry A x ρ ν _ _ _ _ R hM hν (arthurMultipliers μ C.X C.Y C.T I).1
    hR hJ ⟨B,hN,_,ho,⟨(c : ℂ) + 1, by simp⟩,Set.Subset.refl _,hB⟩⟩

set_option maxHeartbeats 4200000 in
private theorem reverse_direction (a : A.D.M → ℝ) (hM : IsClosed (A.D.M : Set G))
    (hν : MeasurePreserving x.transports_pullback.quotient ν ρ)
    (ha : IsLine A.family a) (hp : PointPresentation.{g,r,v,t} (flipLine A) x ν)
    (hm : ReflectionMeasure A.D x ν) :
    ∃ c : ℝ, ∃ R, Chamber A x ρ ν {s | c < (-s).re}
      (fun s => (ζ : ℂ) * C.multiplier μ I (-s))
      (fun s => arthurSameLevi μ C.X C.Y C.T (-s))
      (fun s => (ζ : ℂ) * C.left μ I (-s)) R := by
  obtain ⟨h₁,h₂,h₃⟩ := gradedEntireQuotients arthurMultipliers μ C.X C.Y C.T I
  obtain ⟨c,R₀,B₀,hR,hN,hJ,hB⟩ := raw (flipLine A) x ρ ν _ _ _ _ hM hν
    (line_flip A a ha) hp hm (mul_unit h₁ ζ) h₂ (mul_unit h₃ ζ)
  obtain ⟨R, hr⟩ := unflip
    (fun s => (A.induced s).act.IntertwiningMap ((A.translate x).induced s).act) R₀
  obtain ⟨B, hb⟩ := unflip (fun s => SameLeviFamily A.D.M (A.family s)) B₀
  subst R₀
  subst B₀
  let N := fun s => x.normalizedOperator (A.family s) (B s) ((ζ : ℂ) * C.left μ I (-s))
  have hr' := cleared_flip A (A.translate x) R hR
  have hn' : A.ClearedValues (A.translate x) N := by
    apply cleared_flip
    simp only [N, neg_neg]
    exact hN
  let U := {s : ℂ | c < (-s).re}
  have ho : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_neg)
  have hn : U.Nonempty := by
    refine ⟨-((c : ℂ) + 1), ?_⟩
    change c < (- -((c : ℂ) + 1)).re
    simp
  refine ⟨c,R,compare_entry A x ρ ν U _ _ _ R hM hν ?_ hr' ?_
    ⟨B,hn',U,ho,hn,Set.Subset.refl _,?_⟩⟩
  · intro s
    rw [ArthurBlock.multiplier, (arthurMultipliers μ C.X C.Y C.T I).1, ← mul_assoc]
    rfl
  · intro s
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, -z = s := ⟨-s, neg_neg _⟩
    simp only [U, Set.mem_ofPred_eq, neg_neg]
    exact hJ z
  · intro s
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, -z = s := ⟨-s, neg_neg _⟩
    simp only [U, Set.mem_ofPred_eq, neg_neg]
    exact hB z

end
end Langlands.Endoscopy.CoTempered.MainDiagram.LiteralInverse

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open LiteralInverse
universe u g r v t

set_option maxHeartbeats 2500000 in
theorem reflectionChambers : ReflectionChambersStatement.{u,g,r,v,t} := by
  intro G _ _ _ _ _ K A p _ F ψ μ C I x _ _ _ _ ρ ν a hM ha hν hm
  constructor
  · intro hp
    exact forward A x ρ ν μ C I a hM hν ha hp hm
  · intro hp ζ
    exact reverse_direction A x ρ ν μ C I ζ a hM hν ha hp hm

end Langlands.Endoscopy.CoTempered.MainDiagram
