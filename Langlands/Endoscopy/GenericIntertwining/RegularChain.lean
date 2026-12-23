import Langlands.Endoscopy.GenericIntertwining.StandardRegular
import Langlands.Endoscopy.GenericIntertwining.RationalApplication

/-! # Whittaker coefficients from regular values of the three standard maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v z

section Specialization

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G} {w : Lift D E}
    {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}

/-- It suffices to have the coefficient equation along points accumulating
at the start. The set of such points may depend on the flat section. -/
theorem Lift.LineEvaluations.whittaker_of_frequently (y : w.LineEvaluations π J R)
    {s : ℂ} (hs : s ∈ y.S) {C r : ℂ → ℂ} (hC : MeromorphicOn C y.S)
    (h : ∀ f : ∀ z, D.sections (π z), Flat D y.K π f → ∃ᶠ z in 𝓝[≠] s,
      C z * (y.Ωw z).val (J z (f z)) = (y.Ω z).val (f z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = r z • R z f)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) := by
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := y.source.lifts f₀
  have ha := y.source.analytic f hf
  have hb := y.mero f hf
  have hg : LocalCoefficientGerm C (fun z => (y.Ω z).val (f z))
      (fun z => (y.Ωw z).val (J z (f z))) s :=
    (((hC.mul hb) s hs).frequently_eq_iff_eventuallyEq (ha.meromorphicOn s hs)).mp (h f hf)
  have h₀ := hg.continueOn y.source.connected hs y.source.zero hC ha.meromorphicOn hb
  apply h₀.specialize_one _ hp (ha 0 y.source.zero).continuousAt (y.regular f hf)
  filter_upwards [hn] with z hz
  simp only [Pi.mul_apply, hz, map_smul, smul_eq_mul]

end Specialization

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

open HarmonicAnalysis Plancherel
set_option maxHeartbeats 500000
set_option maxRecDepth 4096


attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

attribute [local instance] pointCountable pointMeasurable pointBorel

section Steps


variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


variable [MeasurableSpace k]
variable {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ} {V : Type v}
    [AddCommGroup V] [Module ℂ V] {p : LiftProduct a b w} {X : w.Segment ρ V}
    {v σ : SignedPermutation m} {r : Root m}

variable {C : CompactModel i}

namespace CompactModel.ContinuedStep

variable {s t e : cocharacterLattice S} {P : Positions i s t e χ ψ ξ a.rep b.rep}
    {A : SmoothRep.{0,u,v} ℂ (levi ψ)} (Z : C.ContinuedStep a b P A)
    (p : LiftProduct a b w) (μ₀ : AdditiveHaarMeasure k)
    (z : Z.regular) {π : Representation ℂ (datum χ).M V}
    (ε : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)
    (L : Whittaker.functionals U ρ ((datum χ).ind π))
    (R : Whittaker.functionals U ρ ((datum ξ).ind (w.act π)))
    (M : Whittaker.functionals U ρ ((datum ψ).ind (a.act π)))

/-- The continued outer operator with the two specified functionals. -/
def segment : w.Segment ρ V := ⟨π, Z.total p μ₀ z ε, L, R⟩

/-- Use the same middle functional for the two continued factors. -/
def split : p.Split (Z.segment p μ₀ z ε L R) := ⟨Z.first μ₀ z ε, Z.second μ₀ z ε, M⟩

variable {d₀ d₁ d₂ : BlockWeights m} {c₁ c₂ : ℂ}

theorem coefficient (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
    (h₁ : (Z.split p μ₀ z ε L R M).left.Coefficient c₁)
    (h₂ : MaximalInput (Z.split p μ₀ z ε L R M).right c₂) :
    (Z.segment p μ₀ z ε L R).Coefficient (c₁ * c₂) :=
  (Z.split p μ₀ z ε L R M).coefficient h₁ h₂.coefficient (Z.total_eq_comp p μ₀ z ε H move)

end CompactModel.ContinuedStep

/-- A chain of regular values, indexed by the actual segment produced at
each step. Only a maximal factor requires local coefficient input. -/
inductive RegularChain (C : CompactModel i) (μ₀ : AdditiveHaarMeasure k) (c : Root m → ℂ)
    (ρ : U →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V] :
    ∀ {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)},
      SignedPermutation m → w.Segment ρ V → Prop where
  | empty {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)}
      {X : w.Segment ρ V} (h : X.Carried) : RegularChain C μ₀ c ρ V (initial m) X
  | single {χ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {w : Lift (datum χ) (datum ξ)}
      {σ : SignedPermutation m} {r : Root m} {X : w.Segment ρ V}
      (move : MaximalMove (initial m) σ r) (step : MaximalInput X (c r)) :
      RegularChain C μ₀ c ρ V σ X
  | snoc {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
      {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
      {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
      {v σ : SignedPermutation m} {r : Root m} {s t e : cocharacterLattice S}
      {d₀ d₁ d₂ : BlockWeights m} {P : Positions i s t e χ ψ ξ a.rep b.rep}
      (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (move : MaximalMove v σ r)
      {A : SmoothRep.{0,u,v} ℂ (levi ψ)} (Z : C.ContinuedStep a b P A) (z : Z.regular)
      {π : Representation ℂ (datum χ).M V}
      (ε : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)
      (L : Whittaker.functionals U ρ ((datum χ).ind π))
      (R : Whittaker.functionals U ρ ((datum ξ).ind (w.act π)))
      (M : Whittaker.functionals U ρ ((datum ψ).ind (a.act π)))
      (previous : RegularChain C μ₀ c ρ V v (Z.split p μ₀ z ε L R M).left)
      (step : MaximalInput (Z.split p μ₀ z ε L R M).right (c r)) :
      RegularChain C μ₀ c ρ V σ (Z.segment p μ₀ z ε L R)

variable {μ₀ : AdditiveHaarMeasure k} {c : Root m → ℂ}

/-- Each new inversion contributes its own maximal coefficient. -/
theorem RegularChain.coefficient (path : RegularChain C μ₀ c ρ V σ X) :
    X.Coefficient (∏ j ∈ inversions σ, c j) := by
  induction path with
  | empty h => rw [inversions_initial, Finset.prod_empty]; exact h.coefficient
  | single move step =>
    rw [move.inversions_eq.1, Finset.prod_insert move.inversions_eq.2, inversions_initial,
      Finset.prod_empty, mul_one]
    exact step.coefficient
  | snoc p H move Z z ε L R M _ step ih =>
    rw [move.inversions_eq.1, Finset.prod_insert move.inversions_eq.2, mul_comm]
    exact Z.coefficient p μ₀ z ε L R M H move ih step

theorem RegularChain.ordered (path : RegularChain C μ₀ c ρ V σ X)
    {l : List (Root m)} (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (f : (datum χ).sections X.π) :
    (l.map c).prod * X.target.val (X.J f) = X.source.val f := by
  rw [← List.prod_toFinset _ hl, he]
  exact path.coefficient f

end Steps

set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)} {V : Type z} [AddCommGroup V] [Module ℂ V]
    {σ : SignedPermutation m}

open PairAssembly

variable {x : PairAssembly.{u,v} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {J R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}

variable {C : CompactModel i}

/-- Points of the line where the actual operator admits a regular chain
with the self-dual measure need only accumulate at the chosen start. -/
def RegularValues (C : CompactModel i) (x : PairAssembly.{u,v} F E m) (d : Direction m)
    (σ : SignedPermutation m) (g : Root m → List ShahidiGrade) (y : w.LineEvaluations π J R)
    (s : ℂ) : Prop :=
  ∃ᶠ z in 𝓝[≠] s, RegularChain C x.μ.val
    (fun r => (x.line d r).shahidi x.lam (g r) (slope d r) z) y.χ V σ
    (w := w) ⟨π z, J z, y.Ω z, y.Ωw z⟩

theorem RegularValues.coefficient (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hg : x.MatchesGrades d l g s)
    (hr : RegularValues C x d σ g y s) :
    ∃ᶠ z in 𝓝[≠] s, ∀ f : (datum χ).sections (π z),
      (x.factors.table.coefficients d l z).prod * (y.Ωw z).val (J z f) = (y.Ω z).val f := by
  unfold RegularValues at hr
  refine (hr.and_eventually hg.coefficients).mono ?_
  rintro z ⟨path, hz⟩
  rw [← hz]
  exact fun f => path.ordered hl he f

/-- Apply the regular chain to the ground-field coefficients and use the
scalar product limit at zero. -/
theorem RegularValues.whittaker (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : RegularValues C x d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) := by
  refine y.whittaker_of_frequently hs (C := fun z => (x.factors.table.coefficients d l z).prod)
    (r := x.factors.table.normalizer d l)
    ?_ ?_ ((x.reduction d hA).rescale (J := fun z f => J z f) (R := fun z f => R z f) hn)
    (x.factors.table.limit d h.stable hl he)
  · rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  intro f _
  exact (hr.coefficient hl he y hg).mono fun z hz => hz (f z)

/-- Specialize on the residual model, then translate by the exceptional
representative. The scalar comparisons refer to the original operator. -/
theorem RegularValues.exceptional (ε : Conjugator (datum χ) (datum ξ)) (w : Lift (datum χ) (datum χ)) (π : ℂ → Representation ℂ (datum χ).M V)
    {J R : ∀ z, ((datum ξ).ind (ε.toLift.act (π z))).IntertwiningMap
      ((datum χ).ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : RegularValues C x d σ g y s)
    {B : ArthurLine (InversionField F E)} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum ξ).sections (ε.toLift.act (π z)),
      R z f = (B.scalar x.lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (y.Ω 0)
      (ε.target w (π 0) (y.Ωw 0)) := by
  have hn' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum ξ).sections (ε.toLift.act (π z)),
      R z f = (A.scalar x.lam z)⁻¹ • J z f := by
    filter_upwards [ArthurLine.scalar_congr x.lam hb h₀ h₁ h₂, hn] with z eq hz
    rwa [← eq]
  have hR := hr.whittaker hA h hl he y hs hg hn'
  apply LinearMap.ext
  intro f
  exact (ε.target_translate w (π 0) (y.Ωw 0) (R 0) f).trans
    (LinearMap.congr_fun hR (ε.left (π 0) f))

end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
