import Langlands.Endoscopy.CoTempered.MaximalRegularity
import Langlands.Endoscopy.CoTempered.ReflectionChambersProof
import Langlands.Endoscopy.CoTempered.ReflectionSpecializationProof
import Langlands.Endoscopy.CoTempered.LiteralInverseProof
import Langlands.Endoscopy.CoTempered.ReflectionAdjointProof
import Langlands.Endoscopy.CoTempered.ReflectionInverseOnProof

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Filter _root_.Topology MeasureTheory MaximalReflection ReflectionInverseOn
open ReflectionAdjoint LiteralInverse Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open scoped ComplexConjugate

universe u g v x y i j

namespace LiteralInverse
section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K) (w : Lift A.D A.D)
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)]
  (ρ : Measure w.domain) (a : A.D.M → ℝ)

private def Compared (σ m κ : ℂ → ℂ) (B : ∀ s, SameLeviFamily A.D.M (A.family s)) : Prop :=
  ∃ (c : ℝ) (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s)))),
    (∀ d : ℝ, c ≤ d → 0 < d → ClearedIntegral A w ρ m {s | d < (σ s).re} R) ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), R s = w.normalizedOperator (A.family s) (B s) (κ s)

set_option maxHeartbeats 3600000 in
omit [BorelSpace w.domain] [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)] in
private theorem compared (σ m mA κ : ℂ → ℂ) (B : ∀ s, SameLeviFamily A.D.M (A.family s))
    (hσ : Continuous σ) (h₀ : σ 0 = 0) (hs : Function.Surjective σ)
    (he : ∀ c : ℝ, Entry A w (sameMeasure w ρ) {s | c < (σ s).re} mA κ B)
    (h : ∃ c : ℝ, ∃ R, Chamber A w ρ (sameMeasure w ρ) {s | c < (σ s).re} m mA κ R) :
    Compared A w ρ σ m κ B := by
  obtain ⟨c,R,hr,hj,_,hcomp⟩ := h
  refine ⟨c,R,?_,hcomp B (he c)⟩
  intro d hd hpos
  refine ⟨hr,isOpen_lt continuous_const (Complex.continuous_re.comp hσ),?_,?_,?_⟩
  · obtain ⟨s,rfl'⟩ := hs ((d : ℂ) + 1)
    exact ⟨s,by simp [rfl']⟩
  · simpa [h₀] using (not_lt.mpr hpos.le : ¬ d < 0)
  · exact fun s h => hj s (lt_of_le_of_lt hd h)

variable [T2Space G] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
  (C : ArthurBlock F) (I : InversionFields ψ) (B : ∀ s, SameLeviFamily A.D.M (A.family s))

set_option maxHeartbeats 2600000 in
private theorem forward_compare (ha : IsLine A.family a)
    (h : OnChamber.{g,v,i,j} A w ρ id (arthurSameLevi μ C.X C.Y C.T) (C.left μ I) B) :
    Compared A w ρ id (C.multiplier μ I) (C.left μ I) B := by
  obtain ⟨hM,hm,hp,he⟩ := h
  exact compared A w ρ _ _ _ _ B continuous_id rfl Function.surjective_id he
    ((reflectionChambers A μ C I w ρ _ a hM ha (same_preserves w ρ) hm).1 hp)

set_option maxHeartbeats 2600000 in
private theorem reverse_compare (ζ : ℂˣ) (ha : IsLine A.family a)
    (h : OnChamber.{g,v,i,j} A w ρ (fun s => -s)
      (fun s => arthurSameLevi μ C.X C.Y C.T (-s)) (fun s => (ζ : ℂ) * C.left μ I (-s)) B) :
    Compared A w ρ (fun s => -s) (fun s => (ζ : ℂ) * C.multiplier μ I (-s))
      (fun s => (ζ : ℂ) * C.left μ I (-s)) B := by
  obtain ⟨hM,hm,hp,he⟩ := h
  exact compared A w ρ _ _ _ _ B continuous_neg neg_zero (fun z => ⟨-z,neg_neg _⟩) he
    ((reflectionChambers A μ C I w ρ _ a hM ha (same_preserves w ρ) hm).2 hp ζ)
end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K) (w : Lift A.D A.D)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem product_rep : ∃ (ls ε : G) (h : ∀ g : G, g ∈ A.D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ A.D.M),
    w = titsLift A.D ls ε h := by
  refine ⟨w.rep, 1, by simpa using w.carries, ?_⟩
  cases w
  simp [titsLift]

set_option maxHeartbeats 4200000 in
private theorem inversion
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
    (C C' : ArthurBlock F) (I I' : InversionFields ψ) (ζ : ℂˣ)
    (B : ∀ s, SameLeviFamily A.D.M (A.family s))
    (B' : ∀ s, SameLeviFamily A.D.M (w.act (A.family s)))
    (B'' : ∀ s, SameLeviFamily A.D.M ((back w).act (w.act (A.family s))))
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
    (T : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
      (A.D.ind ((back w).act (w.act (A.family s)))))
    (hop : C.Opposite μ C') (hc : (ζ : ℂ) * C'.left μ I' 0 * C.left μ I 0 = 1)
    (h : ArthurRelations A w B B' B'')
    (hr : ∀ᶠ s in 𝓝[≠] (0 : ℂ), R s = w.normalizedOperator (A.family s) (B s) (C.left μ I s))
    (ht : ∀ᶠ s in 𝓝[≠] (0 : ℂ), T s = (back w).normalizedOperator (w.act (A.family s))
      (B' s) ((ζ : ℂ) * C'.left μ I' (-s))) :
    PuncturedInverse R (returnOperator (forthBack w) rfl A.family T) := by
  obtain ⟨ls,ε,hw,rfl⟩ := product_rep A w
  let z := titsLift A.D ls ε hw
  let L := returnOperator (forthBack z) rfl A.family T
  have hi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, L s ((1 : ℂ) • R s f) = f) ∧
      ∀ g, (1 : ℂ) • R s (L s g) = g := by
    refine reflectionInverseOn A.D ls ε hw A.family (fun _ => 1) R L (forthBack z) (backForth z)
      B B' B'' (C.left μ I) (fun s => (ζ : ℂ) * C'.left μ I' (-s)) (C.left μ I) rfl rfl ?_
    filter_upwards [h,hr,ht] with s hs hR hT
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs
    obtain ⟨h₇,h₈⟩ := left_laws z μ C C' I I' ζ (A.family s) hop hc s
    refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun f => (one_smul ℂ _).trans (congrArg (· f) hR),?_⟩
    intro g x
    exact congrArg (fun y => A.D.eval ((back z).act (z.act (A.family s))) (y g) x) hT
  simp only [one_smul] at hi
  exact hi
end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (U : Set ℂ)

set_option maxHeartbeats 3000000 in
private theorem reverse_integral {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]
    {z d : Lift D D} (p : LiftProduct z (back z) d) (hd : d.rep = 1)
    [MeasurableSpace (reverseDomain z)] (μ' : Measure (reverseDomain z))
    (π : ℂ → Representation ℂ D.M V) (r' : ℂ → ℂ)
    (B : ∀ s, (D.ind (z.act (π s))).IntertwiningMap (D.ind ((back z).act (z.act (π s)))))
    (hi : ∀ t ∈ (fun s : ℂ => -conj s) '' U,
      ∃ J : (D.ind (z.act (π t))).IntertwiningMap (D.ind ((back z).act (z.act (π t)))),
        (back z).Realizes (z.act (π t)) μ' J ∧ ∀ g, B t g = (r' t)⁻¹ • J g) :
    ∀ t ∈ (fun s : ℂ => -conj s) '' U,
      ∃ J : (D.ind (z.act (π t))).IntertwiningMap (D.ind (π t)),
        ReverseIntegral z (π t) μ' J ∧ ∀ g, returnOperator p hd π B t g = (r' t)⁻¹ • J g := by
  intro t ht
  obtain ⟨J, hJ, hT⟩ := hi t ht
  let φ := D.map (returnCast p hd (π t))
  refine ⟨φ.comp J, hJ, fun g => ?_⟩
  change φ (B t g) = (r' t)⁻¹ • φ (J g)
  rw [hT, map_smul]

end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,v,0} ℂ K)
  (ls ε : G) (hw : ∀ g : G, g ∈ A.D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ A.D.M)
local notation "w" => titsLift A.D ls ε hw

open LiteralInverse

local notation "bInv" => back (titsLift A.D ls ε hw)
variable {c : Lift A.D A.D}
  (q : LiftProduct (titsLift A.D ls ε hw) (back (titsLift A.D ls ε hw)) c) (hc : c.rep = 1)
  (a : A.D.M → ℝ) (U : Set ℂ)
  (T : ∀ s, (A.D.ind ((titsLift A.D ls ε hw).act (A.family s))).IntertwiningMap
    (A.D.ind ((back (titsLift A.D ls ε hw)).act ((titsLift A.D ls ε hw).act (A.family s)))))

set_option maxHeartbeats 1800000 in
private theorem compact_coeffs (z : Lift A.D A.D)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (z.act (A.family s))))
    (ha : IsLine A.family a) (hr : A.ClearedValues (A.translate z) R) :
    (∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω, MeromorphicOn (coeff R f x ω) Set.univ) ∧
    ∀ᶠ t in imaginaryAxis, ∀ f, Flat A.D K.toSubgroup A.family f → ∀ x ω,
      AnalyticAt ℂ (coeff R f x ω) t := by
  have h := A.clearedCoefficients z a R ha hr
  exact ⟨h.1, imaginaryAxis_le h.2⟩

set_option maxHeartbeats 3000000 in
private theorem reverse_coeffs (ha : IsLine A.family a)
    (ht : (A.translate w).ClearedValues ((A.translate w).translate bInv) T) :
    let L := returnOperator q hc A.family T
    (∀ g, Flat A.D K.toSubgroup (fun s => (w).act (A.family s)) g → ∀ x ω, ∀ s ∈ (Set.univ : Set ℂ),
      MeromorphicAt (coeff L g x ω) (-conj s)) ∧
    ∀ᶠ s in imaginaryAxis, ∀ g, Flat A.D K.toSubgroup (fun s => (w).act (A.family s)) g →
      ∀ x ω, AnalyticAt ℂ (coeff L g x ω) s := by
  have h := compact_coeffs (A.translate w) (a ∘ (w).levi.symm) bInv T
    (fun s m => ha s ((w).levi.symm m)) ht
  exact ⟨fun g hg x ω s _ => h.1 g hg x ω (-conj s) trivial, h.2⟩

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace A.D.M] [BorelSpace A.D.M] [MeasurableSpace A.D.N] [BorelSpace A.D.N]
  [MeasurableSpace (titsLift A.D ls ε hw).domain]
  [MeasurableSpace (reverseDomain (titsLift A.D ls ε hw))]

set_option maxHeartbeats 7000000 in
private theorem adjoint_of_integrals
    (ν : Measure G) [ν.IsHaarMeasure] (dm : Measure A.D.M) [dm.IsHaarMeasure] [SFinite dm]
    (dn : Measure A.D.N) [dn.IsHaarMeasure] (μ : Measure (w).domain)
    (μ' : Measure (reverseDomain w)) (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ)
    (N : ℕ) (L : LeviTensor.{u,g,v,x,y} N (A.family 0) β)
    (r r' : ℂ → ℂ)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind ((w).act (A.family s))))
    (geo : Geometry K.toSubgroup w dm dn μ μ')
    (ha : IsLine A.family a) (hca : Continuous a) (hma : ∀ m n, a (m * n) = a m + a n)
    (hb : IsInner β) (hg : L.UnitaryGL) (hh : L.UnitaryBelow)
    (hr : A.ClearedValues (A.translate w) R)
    (ht : (A.translate w).ClearedValues ((A.translate w).translate bInv) T)
    (ho : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ s ∈ U, ∃ J : (A.D.ind (A.family s)).IntertwiningMap
      (A.D.ind ((w).act (A.family s))),
      (w).Realizes (A.family s) μ J ∧ ∀ f, R s f = (r s)⁻¹ • J f)
    (hj : ∀ t ∈ (fun s : ℂ => -conj s) '' U,
      ∃ J : (A.D.ind ((w).act (A.family t))).IntertwiningMap
        (A.D.ind ((bInv).act ((w).act (A.family t)))),
        (bInv).Realizes ((w).act (A.family t)) μ' J ∧ ∀ g, T t g = (r' t)⁻¹ • J g)
    (hs : AdjointScalars.{u,g} w r r' (fun _ => 1) U) :
    AxisAdjoint R (returnOperator (forthBack w) rfl A.family T) K.toSubgroup ν β := by
  have hr' := compact_coeffs A a w R ha hr
  have ht' := reverse_coeffs A ls ε hw (forthBack w) rfl a T ha ht
  have h := reflectionAdjointOfIntegrals A.D K.toSubgroup ν ls ε hw dm dn μ μ' A.family a β N L
    r r' (fun _ => 1) Set.univ U R (returnOperator (forthBack w) rfl A.family T) geo ha hca hma
    (fun s => (A.twisted s).isSmooth) hb hg hh A.exists_flat (A.exists_flat_translate w)
    isOpen_univ isPreconnected_univ trivial (Set.subset_univ _) ho hne hf hr'.1
    (reverse_integral U (forthBack w) rfl μ' A.family r' T hj) ht'.1
    (fun _ _ => analyticAt_const.meromorphicAt) analyticAt_const one_ne_zero hs (hr'.2.and ht'.2)
  simp only [one_smul] at h
  exact h
end

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (A : Series.{g,v,0} ℂ K) (w : Lift A.D A.D)
  [MeasurableSpace A.D.M] [BorelSpace A.D.M] [MeasurableSpace A.D.N] [BorelSpace A.D.N]
  [MeasurableSpace w.domain] [mb : MeasurableSpace (reverseDomain w)]

set_option maxHeartbeats 7000000 in
private theorem adjunction
    (ν : Measure G) [ν.IsHaarMeasure] (dm : Measure A.D.M) [dm.IsHaarMeasure] [SFinite dm]
    (dn : Measure A.D.N) [dn.IsHaarMeasure] (ρ : Measure w.domain) (ρ' : Measure (reverseDomain w))
    (a : A.D.M → ℝ) (β : A.A →ₗ⋆[ℂ] A.A →ₗ[ℂ] ℂ)
    (N : ℕ) (L : LeviTensor.{u,g,v,x,y} N (A.family 0) β)
    (m m' : ℂ → ℂ) (c : ℝ)
    (R : ∀ s, (A.D.ind (A.family s)).IntertwiningMap (A.D.ind (w.act (A.family s))))
    (T : ∀ s, (A.D.ind (w.act (A.family s))).IntertwiningMap
      (A.D.ind ((back w).act (w.act (A.family s)))))
    (geo : Geometry K.toSubgroup w dm dn ρ ρ')
    (ha : IsLine A.family a) (hca : Continuous a) (hma : ∀ x y, a (x * y) = a x + a y)
    (hb : IsInner β) (hg : L.UnitaryGL) (hh : L.UnitaryBelow)
    (hr : ClearedIntegral A w ρ m {s | c < s.re} R)
    (ht : @ClearedIntegral G _ _ _ _ K (A.translate w) (back w) mb ρ' m' {s | c < (-s).re} T)
    (hs : AdjointScalars.{u,g} w (fun s => (m s)⁻¹) (fun t => (m' t)⁻¹) (fun _ => 1)
      {s | c < s.re}) :
    AxisAdjoint R (returnOperator (forthBack w) rfl A.family T) K.toSubgroup ν β := by
  obtain ⟨ls,ε,hw,rfl⟩ := product_rep A w
  obtain ⟨hr,ho,hne,_,hf⟩ := hr
  obtain ⟨ht,_,_,_,hj⟩ := ht
  refine adjoint_of_integrals A ls ε hw a {s | c < s.re} T ν dm dn ρ ρ' β N L
    (fun s => (m s)⁻¹) (fun s => (m' s)⁻¹) R geo ha hca hma hb hg hh hr ht ho hne ?_ ?_ hs
  · simp only [inv_inv]
    exact hf
  · rintro _ ⟨s,hs,rfl⟩
    change c < s.re at hs
    have h : c < (-(-conj s)).re := by simpa only [neg_neg, Complex.conj_re] using hs
    simp only [inv_inv]
    exact hj (-conj s) h
end

end LiteralInverse

set_option maxHeartbeats 7000000 in
theorem maximalRegularity : MaximalRegularityStatement.{u,g,v,x,y,i,j} := by
  intro G _ _ _ _ _ _ _ _ K A w _ _ _ _ mw _ mb hb' _ _ mr hr' ν _ dm _ _ dn _ ρ ρ'
    a β N L p _ F ψ μ blocks fields B B' B'' C C' I I' ζ geo ha hca hma hb hg hh had had'
    hop hn hch hch' hrel
  obtain ⟨c₁,R,hR,hr⟩ := forward_compare A w ρ a μ C I B ha hch
  obtain ⟨c₂,T,hT,ht⟩ := @reverse_compare G _ _ _ _ K (A.translate w) (back w) mb hb' mr hr'
    ρ' (a ∘ w.levi.symm) _ p _ F ψ μ C' I' B' ζ (fun s n => ha s (w.levi.symm n)) hch'
  let c := max (max c₁ c₂) 0 + 1
  have hc : max (max c₁ c₂) 0 < c := lt_add_one _
  have hc₀ : 0 < c := lt_of_le_of_lt (le_max_right _ _) hc
  have hc₁ : max c₁ c₂ ≤ c := (le_max_left _ _).trans hc.le
  have hR' := hR c ((le_max_left _ _).trans hc₁) hc₀
  have hT' := hT c ((le_max_right _ _).trans hc₁) hc₀
  have hi := inversion A w μ C C' I I' ζ B B' B'' R T hop
    (correction_product μ C C' I I') hrel hr ht
  have hj := adjunction A w ν dm dn ρ ρ' a β N L (C.multiplier μ I)
    (fun s => (ζ : ℂ) * C'.multiplier μ I' (-s)) c R T geo ha hca hma hb hg hh hR' hT'
    (literalScalars μ w {s | c < s.re} blocks fields hop hn)
  obtain ⟨S,V,hS,hV,hpair⟩ := @reflectionSpecialization G _ _ _ _ _ _ K A w (back w)
    (unitLift A.D) (forthBack w) rfl mw mb ρ ρ' (C.multiplier μ I)
    (fun s => (ζ : ℂ) * C'.multiplier μ I' (-s)) {s | c < s.re} {s | c < (-s).re}
    ν _ a β R T ha hca hma hb had had' hR' hT' hi hj
  exact ⟨c,hc₀,S,V,hS.2,hV.2,hpair⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
