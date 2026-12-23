import Langlands.Endoscopy.CoTempered.WeylChange
import Langlands.Endoscopy.CoTempered.PacketProducts
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Standard integral data for the arrows in the mixed diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Plancherel.UnramifiedOperatorFamily Mixed Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

namespace Series

theorem induced_admissible_of_levi (h : A.A.IsAdmissible) (p : Parameters b k) :
    IsAdmissible (A.induced p).act := by
  let : CompactSpace (Induction.LeftQuotient A.D.P) := by
    apply Induction.compactSpace_leftQuotient_of_compact_representatives A.D.P A.compact
    intro g
    obtain ⟨u,t,hu⟩ := A.iwasawa g
    exact ⟨u,u.property,t,t.property,hu⟩
  exact Aubert.General.normalizedInductionFunctor_obj_isAdmissible A.D.split A.D.closed
    A.projection (A.twisted p) ((SmoothRep.isAdmissible_twist_iff _ _ A.A).mpr h)

omit [LocallyCompactSpace G] in
theorem WeylChange.admissible (D : A.WeylChange B) (h : A.A.IsAdmissible) :
    B.A.IsAdmissible := by
  have ht : (A.twisted 0).IsAdmissible := (SmoothRep.isAdmissible_twist_iff _ _ A.A).mpr h
  have ht' : (B.twisted 0).IsAdmissible := isAdmissible_of_equiv (D.identify 0)
    (isAdmissible_comp_continuousMulEquiv (A.twisted 0).representation D.w.levi.symm ht)
  exact (SmoothRep.isAdmissible_twist_iff _ _ B.A).mp ht'

/-- An integral family on an initial character set. Rationality is imposed
on the normalized compact maps, allowing cancellation of common factors. -/
structure IntegralData (A B : Series.{g,r,0} (Parameters b k) K) where
  change : A.WeylChange B
  entire : A.EntireTwists
  Ω : Set (unramifiedCharacters A.ν)
  x : Parameters b k
  chamber : ∀ᶠ p in 𝓝 x, A.χ p ∈ Ω
  J : ∀ z : Ω, StandardIntegral change.w
    (A.A.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν z.val))
  scalar : Ω → ℂ
  cont : RationalOperatorContinuationData Ω (fun z => scalar z • change.compact J z)

namespace IntegralData
variable (I : A.IntegralData B)

/-- An uncancelled presentation is available by multiplying a continued
standard integral by a regular-function fraction. -/
def ofRatio (D : A.WeylChange B) (hA : A.EntireTwists) {Ω : Set (unramifiedCharacters A.ν)}
    (x : Parameters b k) (hx : ∀ᶠ p in 𝓝 x, A.χ p ∈ Ω)
    (J : ∀ z : Ω, StandardIntegral D.w
      (A.A.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν z.val)))
    (R : RationalOperatorContinuationData Ω (D.compact J))
    (a d : unramifiedRegularFunctions A.ν) (hd : ∀ z : Ω, d.val z.val ≠ 0) :
    A.IntegralData B :=
  ⟨D, hA, Ω, x, hx, J, fun z => a.val z.val / d.val z.val, R.regularRatio a d hd⟩

private theorem compact (p : Parameters b k) (h : A.χ p ∈ I.Ω) (f : (A.induced p).Sec) :
    I.change.back.picture p (I.scalar ⟨A.χ p,h⟩ • (I.J ⟨A.χ p,h⟩).sameLevi f) =
      (I.scalar ⟨A.χ p,h⟩ • I.change.compact I.J ⟨A.χ p,h⟩) (A.picture p f) :=
  (map_smul (I.change.back.picture p).toLinearEquiv (I.scalar ⟨A.χ p,h⟩)
    ((I.J ⟨A.χ p,h⟩).sameLevi f)).trans
      (congrArg (fun v : I.change.back.Space => I.scalar ⟨A.χ p,h⟩ • v)
        (I.change.compact_apply I.J p h f).symm)

def initial : A.Initial I.change.back :=
  let z : I.Ω := ⟨A.χ I.x,I.chamber.self_of_nhds⟩
  Initial.ofInduced (I.J z).source (I.J z).target I.entire I.entire I.cont I.x
    (I.chamber.mono fun p h =>
      ⟨h, I.scalar ⟨A.χ p,h⟩ • (I.J ⟨A.χ p,h⟩).sameLevi, I.compact p h⟩)

def arrow (p : Parameters b k) : (A.induced p).act.IntertwiningMap (B.induced p).act :=
  I.change.arrow I.initial p

def rational : A.RationalArrow B I.arrow := I.change.rational I.initial.rational

theorem den (p : Parameters b k) : I.rational.den p = I.cont.denominator.val (A.χ p) := rfl

theorem den_ne (p : Parameters b k) (h : A.χ p ∈ I.Ω) : I.rational.den p ≠ 0 :=
  I.cont.denominator_nonzero ⟨A.χ p,h⟩

theorem integral (p : Parameters b k) (h : A.χ p ∈ I.Ω) (f : (A.induced p).Sec) :
    I.arrow p f = I.scalar ⟨A.χ p,h⟩ •
      B.D.map (I.change.identify p) ((I.J ⟨A.χ p,h⟩).weyl f) :=
  I.change.standard I.initial p h (I.J ⟨A.χ p,h⟩) _ (I.compact p h) f

section Cancellation
variable (d : unramifiedRegularFunctions A.ν)
  (N : unramifiedCharacters A.ν → A.Space →ₗ[ℂ] I.change.back.Space)
  (poly : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
  (cross : ∀ z, I.cont.denominator.val z • N z = d.val z • I.cont.numerator z)

/-- If the new denominator is nonzero somewhere on the mixed parameters,
its nonzero locus still meets the initial chamber in a neighborhood. -/
private theorem chamber_ne (hd : ∃ p, d.val (A.χ p) ≠ 0) :
    ∃ x, ∀ᶠ p in 𝓝 x, A.χ p ∈ I.Ω ∩ {z | d.val z ≠ 0} := by
  have ha := I.entire.regular d
  have hf : ∃ x, (∀ᶠ p in 𝓝 x, A.χ p ∈ I.Ω) ∧ d.val (A.χ x) ≠ 0 := by
    by_contra! h
    obtain ⟨p,hp⟩ := hd
    apply hp
    exact ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℂ))
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ I.x)
      (I.chamber.eventually_nhds.mono fun q hq => h q hq) (Set.mem_univ p)
  obtain ⟨x,hx,h⟩ := hf
  exact ⟨x, hx.and ((ha x (Set.mem_univ _)).continuousAt.eventually_ne h)⟩

include cross in
private theorem clears (z : I.Ω) : N z.val =
    d.val z.val • (I.scalar z • I.change.compact I.J z) := by
  apply (smul_right_injective _ (I.cont.denominator_nonzero z))
  dsimp only
  rw [cross, I.cont.clears z, smul_comm]

/-- Replace the cleared pair using a polynomial cross identity. Only
initial points where the replacement denominator vanishes are discarded. -/
def replaceDenominator (hd : ∃ p, d.val (A.χ p) ≠ 0) : A.IntegralData B where
  change := I.change
  entire := I.entire
  Ω := I.Ω ∩ {z | d.val z ≠ 0}
  x := (I.chamber_ne d hd).choose
  chamber := (I.chamber_ne d hd).choose_spec
  J z := I.J ⟨z.val,z.property.1⟩
  scalar z := I.scalar ⟨z.val,z.property.1⟩
  cont := {
    denominator := d
    denominator_nonzero z := z.property.2
    numerator := N
    polynomial := poly
    clears z := I.clears d N cross ⟨z.val,z.property.1⟩ }

/-- Cancellation preserves the actual Weyl operators wherever both
presentations are regular, even outside the convergence region. -/
theorem replace_agrees (hd : ∃ p, d.val (A.χ p) ≠ 0) (p : Parameters b k)
    (h : d.val (A.χ p) ≠ 0) (h' : I.rational.den p ≠ 0) (f : (A.induced p).Sec) :
    (I.replaceDenominator d N poly cross hd).arrow p f = I.arrow p f := by
  let z := A.χ p
  let v := A.picture p f
  have eq : (d.val z)⁻¹ • N z v =
      (I.cont.denominator.val z)⁻¹ • I.cont.numerator z v := by
    have hc := congrArg (fun L : A.Space →ₗ[ℂ] I.change.back.Space => L v) (cross z)
    change I.cont.denominator.val z • N z v = d.val z • I.cont.numerator z v at hc
    have hp : I.cont.denominator.val z ≠ 0 := h'
    calc
      _ = (d.val z)⁻¹ • ((I.cont.denominator.val z)⁻¹ • (I.cont.denominator.val z • N z v)) := by
        rw [inv_smul_smul₀ hp]
      _ = _ := by rw [hc, smul_comm, inv_smul_smul₀ h]
  exact congrArg (fun y : I.change.back.Space =>
    I.change.move p ((I.change.back.picture p).toLinearEquiv.symm y)) eq

end Cancellation
end IntegralData
end Series

namespace Mixed
open BlockOrders

/-- The six families of integrals may have different initial regions. -/
structure IntegralDiagram (b : ℕ+) (k : ℕ) (K : OpenSubgroup G) where
  P₂ : Series.{g,r,0} (Parameters b k) K
  w₂ : Lift P₂.D P₂.D
  P₁ : Series.{g,r,0} (Parameters b k) K
  P₀ : Series.{g,r,0} (Parameters b k) K
  wP₁ : Series.{g,r,0} (Parameters b k) K
  wP₀ : Series.{g,r,0} (Parameters b k) K
  reorder : P₂.IntegralData P₁
  long : P₁.IntegralData P₀
  bottom : P₀.IntegralData wP₀
  sorted : P₂.IntegralData (P₂.translate w₂)
  top : sorted.change.w = w₂
  topId : ∀ p (v : P₂.A), sorted.change.identify p v = v
  reorder' : (P₂.translate w₂).IntegralData wP₁
  long' : wP₁.IntegralData wP₀
  adm : P₂.A.IsAdmissible

namespace IntegralDiagram
variable (Y : IntegralDiagram.{g,r} b k K)

def upper : UpperSeries.{g,r} b k K where
  P₂ := Y.P₂
  w₂ := Y.w₂
  P₁ := Y.P₁
  P₀ := Y.P₀
  wP₁ := Y.wP₁
  wP₀ := Y.wP₀
  reorder := Y.reorder.arrow
  long := Y.long.arrow
  bottom := Y.bottom.arrow
  sorted := Y.sorted.arrow
  reorder' := Y.reorder'.arrow
  long' := Y.long'.arrow
  admOne := Series.induced_admissible_of_levi (Y.reorder.change.admissible Y.adm) 0
  admZero := Series.induced_admissible_of_levi
    (Y.long.change.admissible (Y.reorder.change.admissible Y.adm)) 0
  admTwo' := Series.induced_admissible_of_levi (Y.sorted.change.admissible Y.adm) 0
  admOne' := Series.induced_admissible_of_levi
    (Y.reorder'.change.admissible (Y.sorted.change.admissible Y.adm)) 0

theorem sorted_eval (p : Parameters b k) (h : Y.P₂.χ p ∈ Y.sorted.Ω)
    (f : (Y.P₂.induced p).Sec) (g : G) :
    (Y.upper.sorted p f).1.1 g = Y.sorted.scalar ⟨Y.P₂.χ p,h⟩ •
      ((Y.sorted.J ⟨Y.P₂.χ p,h⟩).weyl f).1.1 g := by
  refine (congrArg (fun y : ((Y.P₂.translate Y.w₂).induced p).Sec => y.1.1 g)
    (Y.sorted.integral p h f)).trans ?_
  exact congrArg (fun v : Y.P₂.A => Y.sorted.scalar ⟨Y.P₂.χ p,h⟩ • v)
    (Y.topId p (((Y.sorted.J ⟨Y.P₂.χ p,h⟩).weyl f).1.1 g))

variable {n : ℕ} (labels : Fin n → Coordinate b k) (e : Fin k → ℝ)

private def unitFactors (I : A.IntegralData B) (s t : Fin n → ℤ)
    (h : I.rational.den (exponents b e 0) ≠ 0) :
    RootDenominator labels e s t I.rational.den :=
  ⟨I.rational.den, I.rational.analytic, h, [], fun _ => (mul_one _).symm⟩

/-- All five denominators which are nonzero at the mark can be kept as
entire units there. Only the bottom one requires a root factorization. -/
def matrix (a : Y.reorder.rational.den (exponents b e 0) ≠ 0)
    (a₁ : Y.long.rational.den (exponents b e 0) ≠ 0)
    (c : Y.sorted.rational.den (exponents b e 0) ≠ 0)
    (a' : Y.reorder'.rational.den (exponents b e 0) ≠ 0)
    (a₁' : Y.long'.rational.den (exponents b e 0) ≠ 0)
    (d : RootDenominator labels e (BlockOrders.bottom (exponent labels e) (wings labels))
      (BlockOrders.bottom (exponent labels e) (-wings labels)) Y.bottom.rational.den) :
    Y.upper.MatrixFactors e where
  n := n
  labels := labels
  A := Y.reorder.rational
  B := Y.long.rational
  C := Y.sorted.rational
  A' := Y.reorder'.rational
  B' := Y.long'.rational
  D := Y.bottom.rational
  rA := unitFactors labels e Y.reorder _ _ a
  rB := unitFactors labels e Y.long _ _ a₁
  rC := unitFactors labels e Y.sorted _ _ c
  rA' := unitFactors labels e Y.reorder' _ _ a'
  rB' := unitFactors labels e Y.long' _ _ a₁'
  rD := d
  ha := fun _ h => False.elim (List.not_mem_nil h)
  hb := fun _ h => False.elim (List.not_mem_nil h)
  hc := fun _ h => False.elim (List.not_mem_nil h)
  ha' := fun _ h => False.elim (List.not_mem_nil h)
  hb' := fun _ h => False.elim (List.not_mem_nil h)

end IntegralDiagram
end Mixed
end Langlands.Endoscopy.CoTempered.MainDiagram
