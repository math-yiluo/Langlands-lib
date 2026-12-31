import Langlands.Endoscopy.CoTempered.MixedAllMatching
import Langlands.Endoscopy.Classification.LateComponentTrace

/-! # The outer-invariant image in the principal comparison of AGIKMS §7.6 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedPrincipalImage
open Langlands.Endoscopy.Classification Packet PacketTable MixedComparisonKeys MixedAllSource
open Langlands.LocalFactor HarmonicAnalysis
open scoped Classical
universe t v k i g r o a u l m z

section Packet
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K)
    (A : (B.group x).ComponentChoice)

/-- Keep the original matching equations and ask for preimages of the averages. -/
def Reverse : Prop :=
  ∀ h : B.S.ConnectedTest (B.P x).group, ∃ f,
    (D.L x).matching (D.L x).principal f (A.average h)

theorem reverse_of_all (h : ToGL D x) : Reverse D x A := fun t => h (A.average t)

theorem reverse_connected (h : (B.group x).identity.toSubgroup.index = 1) :
    Reverse D x (.connected h) ↔ ToGL D x := Iff.rfl

/-- Only full-group character values on the indicated component are compared. -/
def FixedCharacters : Prop :=
  ∀ (π : B.S.Irr (B.P x).group) (h : B.S.ConnectedTest (B.P x).group),
    B.S.theta _ π (A.average h).val = B.S.theta _ π h.val

theorem fixed_of_trace (h : LateComponentTraceStatement.{g,r,r})
    [(B.group x).haar.Regular] : FixedCharacters (B := B) x A :=
  fun π => (h (B.group x) A π).1

/-- The same representative and all multiplicities are retained. The virtual
identity is needed only at zero for the principal comparison. -/
theorem evaluations (J : B.Duality) (hc : FixedCharacters (B := B) x A)
    (hv : MixedAllFactors.VirtualAt J x) (h : B.S.ConnectedTest (B.P x).group) :
    (∀ s, B.S.distribution (B.P x) (B.packet x) s (A.average h).val =
      B.S.distribution (B.P x) (B.packet x) s h.val) ∧
    ∀ w : B.S.Irr (B.P x).group →₀ ℂ,
      B.S.realize _ w (A.average h).val = B.S.realize _ w h.val ∧
      J.realize (B.P x) 0 w (A.average h).val = J.realize (B.P x) 0 w h.val := by
  have he (π : B.S.Irr (B.P x).group) :
      J.virtual (B.P x) 0 π (A.average h).val = J.virtual (B.P x) 0 π h.val := by
    rw [hv π (A.average h), hv π h, hc]
  have hc' (π : B.S.Irr (B.P x).group) :
      (B.Y.group (B.P x).group).theta π (A.average h).val =
        (B.Y.group (B.P x).group).theta π h.val := hc π h
  constructor
  · intro s
    simp only [ECR.Spectrum.distribution, hc']
  · intro w
    simp only [ECR.Spectrum.realize, Duality.realize, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, Pi.smul_apply, hc', he, and_true]

/-- At a marked target the detecting pair alone suffices. -/
theorem nonvanishing (h₁ : D.ECR1 x) {f h}
    (hm : (D.L x).matching (D.L x).principal f h) (hn : (D.L x).extendedTheta f ≠ 0) :
    MixedFactorSign.Nonvanishing D x :=
  ⟨f, h, hm, (h₁ f h hm) ▸ hn⟩

end Packet

/-- Use a signed change of keys on the projected source. The resulting factor
compares all connected tests and its signed identity uses the original cuts. -/
def FactorStatement : Prop :=
  TransportMatchingStatement.{t,v,k,i,g,r,o,a,u,l} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (J : B.Duality)
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (H : F.TopologicalData)
    {x y : Key K} {L M : Multiset B.C.Block} (s : B.Side y L) (d : B.Side x M)
    (A : (B.group s.key).ComponentChoice) (β : ℂ)
    (X : KeyChange.{g,r,i,o,t,v,k,a,u,l} D H s.key d.key β)
    (dual : B.S.Irr s.factor.param.group ≃ B.S.Irr d.factor.param.group),
    (∀ π, HEq (dual π) (J.dual _ π)) → (∀ π, J.sign s.factor.param.group π ^ 2 = 1) →
    β ^ 2 = 1 → D.ECR1 s.key → D.ECR1 d.key →
    D.PrincipalAubert s.key J (D.L s.key).extendedTheta X.twisted →
    MixedAllFactors.VirtualAt J s.key → FixedCharacters (B := B) s.key A → Reverse D s.key A →
    ∃ R : MixedPairing.Factor (S := B.S) (s.eq ▸ B.packet s.key) (d.eq ▸ B.packet d.key),
      R.dual = dual ∧ R.sign = J.sign _ ∧ R.beta = β ∧
      MixedFactorSign.SignedIdentity D s.eq d.eq R X.Y.cuts

open PrincipalCuts _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer TraceFormula
open Langlands.Endoscopy.Classification.PrincipalCuts.Rational
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
set_option maxHeartbeats 2600000

/-- The action on the identity subgroup attached to the choice of component. -/
def act {U : LocalGroup.{g}} (A : U.ComponentChoice) :
    U.identity.toSubgroup ≃ₜ* U.identity.toSubgroup :=
  match A with
  | .connected _ => .refl _
  | .reflected _ D => D.c

/-- Only the reverse local lifting problem is restricted. Invariance is
tested on all retained stable orbital values, before choosing a neighbourhood. -/
def GermsOnImage {L : Type m} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L]
    {G H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : MatchingData N P S) (τ : Equiv.Perm (N.rows E))
    (marked : Prop) : Prop :=
  ∃ (T : Type z) (_ : TopologicalSpace T) (_ : ZeroDimensionalSpace T)
    (X : OrbitParameter α T) (Y : StableParameter E T),
    let label := fun p : N.rows E => Y.value (E.project p.val.val)
    let row := (M.factors.matching M.sourceConverges M.targetConverges M.reps).row
    let stable := fun p : N.rows E => (S.tests M.targetConverges).orbital p.val
    (∀ p : N.rows E, ∀ i : Regular α, i.val ∈ N.locus E p.val → X.value i.val = label p) ∧
    (∀ y : E.testSpace S.χ, (∀ p, stable (τ p) y = stable p y) →
      ∀ t : T, ∃ V : Set T, t ∈ V ∧ IsOpen V ∧
        ∃ f : SchwartzBruhat (rationalPoints G), ∀ p, label p ∈ V → row p f = stable p y) ∧
    (marked → ∀ f : SchwartzBruhat (rationalPoints G), ∀ t : T,
      ∃ V : Set T, t ∈ V ∧ IsOpen V ∧ ∃ y : E.testSpace S.χ,
        ∀ p, label p ∈ V → stable p y = row p f)

section RationalRows
variable {L : Type m} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    {G H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : MatchingData N P S) (τ : Equiv.Perm (N.rows E))

theorem germs_of_all [CharZero L] {marked : Prop} (h : MixedAllMatching.Germs.{m,z} M marked) :
    GermsOnImage.{m,z} M τ marked := by
  obtain ⟨T, top, zero, X, Y, hX, rev, fwd⟩ := h
  exact ⟨T, top, zero, X, Y, hX, fun y _ => rev y, fwd⟩

/-- Ordinary stable orbital evaluation in the matching datum. -/
def stableValue (p : N.rows E) (y : SchwartzBruhat (rationalPoints H)) : ℂ :=
  (S.tests M.targetConverges).orbital p.val (test M.ordinary y)

/-- Symmetry of the *normalized* rows, including the stable measures and
the twisted factors. The two sides have different transformation laws. -/
structure Symmetry (c : rationalPoints H ≃ₜ* rationalPoints H) : Prop where
  square : Function.Involutive c
  perm : Function.Involutive τ
  points : ∀ p, (τ p).val.val = c p.val.val
  covariance : ∀ p y, stableValue M p (Hecke.TestFunction.pullback c.symm.toHomeomorph y) =
    stableValue M (τ p) y
  fixed : ∀ p f,
    (M.factors.matching M.sourceConverges M.targetConverges M.reps).row (τ p) f =
    (M.factors.matching M.sourceConverges M.targetConverges M.reps).row p f

variable {M τ} {c : rationalPoints H ≃ₜ* rationalPoints H}

theorem Symmetry.necessary (symm : Symmetry M τ c) {f y} (hm : M.Matches f y) :
    ∀ p, stableValue M (τ p) y = stableValue M p y :=
  fun p => (hm (τ p)).trans ((symm.fixed p f).trans (hm p).symm)

theorem Symmetry.average (symm : Symmetry M τ c) (p : N.rows E)
    (y : SchwartzBruhat (rationalPoints H)) :
    stableValue M p (Tempered.outerAverage c y) =
      (stableValue M p y + stableValue M (τ p) y) / 2 := by
  rw [← symm.covariance p y]
  let z := Hecke.TestFunction.pullback c.symm.toHomeomorph y
  have hav : test M.ordinary (Tempered.outerAverage c y) =
      (2 : ℂ)⁻¹ • (test M.ordinary y + test M.ordinary z) := rfl
  let O : E.testSpace S.χ →ₗ[ℂ] ℂ := (S.tests M.targetConverges).orbital p.val
  change O (test M.ordinary (Tempered.outerAverage c y)) =
    (O (test M.ordinary y) + O (test M.ordinary z)) / 2
  rw [hav, map_smul, map_add, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem Symmetry.fixed_average (symm : Symmetry M τ c)
    (y : SchwartzBruhat (rationalPoints H)) (p : N.rows E) :
    stableValue M (τ p) (Tempered.outerAverage c y) =
      stableValue M p (Tempered.outerAverage c y) := by
  rw [symm.average, symm.average, symm.perm p, add_comm]

/-- A regular pair with point orbitals, as on a torus with unit point masses.
The compact-open indicator separates the raw and projected range conditions. -/
theorem separating_test (symm : Symmetry M τ c) (p : N.rows E)
    (at_p : ∀ y, stableValue M p y = y p.val.val)
    (at_c : ∀ y, stableValue M (τ p) y = y (τ p).val.val)
    (U : Set (rationalPoints H)) (hU : IsCompact U) (hcl : IsClopen U)
    (hp : p.val.val ∈ U) (hc : (τ p).val.val ∉ U) :
    ∃ y : SchwartzBruhat (rationalPoints H),
      stableValue M p y = 1 ∧ stableValue M (τ p) y = 0 ∧
      (¬ ∃ f, M.Matches f y) ∧
      stableValue M p (Tempered.outerAverage c y) = 1 / 2 ∧
      stableValue M (τ p) (Tempered.outerAverage c y) = 1 / 2 := by
  let y : SchwartzBruhat (rationalPoints H) :=
    ⟨U.indicator (fun _ => 1),
      ((LocallyConstant.const _ (1 : ℂ)).indicator hcl).isLocallyConstant,
      HasCompactSupport.intro hU (fun _ hx => Set.indicator_of_notMem hx _)⟩
  have h₁ : stableValue M p y = 1 := (at_p y).trans (Set.indicator_of_mem hp (fun _ => (1 : ℂ)))
  have h₀ : stableValue M (τ p) y = 0 := (at_c y).trans (Set.indicator_of_notMem hc (fun _ => (1 : ℂ)))
  have half : stableValue M p (Tempered.outerAverage c y) = 1 / 2 := by
    rw [symm.average, h₁, h₀, add_zero]
  refine ⟨y, h₁, h₀, ?_, half, (symm.fixed_average y p).trans half⟩
  rintro ⟨f, hm⟩
  exact zero_ne_one (h₀.symm.trans ((symm.necessary hm p).trans h₁))

end RationalRows

/-- The chart dictionary for a single key. The marked forward direction
uses no symmetry. In the reverse direction, the GL range is computed both
before and after transporting the connected test through the chart. -/
def ChartStatement : Prop :=
  ∀ {L : Type m} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L]
    {G H : GroupScheme (Spec (CommRingCat.of L))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : MatchingData N P S) (τ : Equiv.Perm (N.rows E))
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (D : B.Transfers.{t,v,k,i,g,r,o,a}) (x : Key K)
    [SecondCountableTopology (D.gl x).glGroup.X] [SecondCountableTopology (connected (B.group x)).X]
    (C : OrbitChart (Rational.group P.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α)
      (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1) (marked : Prop),
    D.UsesMatchingData x M C J → GermsOnImage.{m,z} M τ marked →
    (marked → FromGL D x) ∧
    ∀ (A : (B.group x).ComponentChoice) (c : rationalPoints H ≃ₜ* rationalPoints H),
      Symmetry M τ c → (∀ z, J.e (c z) = act A (J.e z)) →
      let read := fun h : B.S.ConnectedTest (B.P x).group =>
        Hecke.TestFunction.pullback J.e.toHomeomorph (restrict (B.group x) h.val)
      (∀ y, ∃ f, M.Matches f (Tempered.outerAverage c y)) ∧
      Reverse D x A ∧
      ∀ h : B.S.ConnectedTest (B.P x).group,
        read (A.average h) = Tempered.outerAverage c (read h) ∧
        (∀ p, stableValue M p (read (A.average h)) =
          (stableValue M p (read h) + stableValue M (τ p) (read h)) / 2) ∧
        ((∃ f, (D.L x).matching (D.L x).principal f h) ↔
          ∀ p, stableValue M (τ p) (read h) = stableValue M p (read h))

/-- The chart range criterion and its application to the signed principal factor. -/
def Statement : Prop :=
  ChartStatement.{t,v,k,i,g,r,o,a,m,z} ∧ FactorStatement.{t,v,k,i,g,r,o,a,u,l}

#check Reverse
#check FixedCharacters
#check FactorStatement
#check GermsOnImage
#check ChartStatement
#check Statement
end Langlands.Endoscopy.CoTempered.MixedPrincipalImage
