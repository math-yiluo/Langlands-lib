import Langlands.Stabilization.Geometric.LocalGermExpansion
import Langlands.Stabilization.Geometric.LocalWeightedLifts
import Langlands.Stabilization.Local.Weighted.WeightedGerm
import Langlands.Stabilization.Local.Weighted.StableGerm

/-! # Stable germ data at a class from the weighted germ expansions -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.HeightChart

set_option autoImplicit false

universe u v w s t l k e q z r

namespace Langlands.Stabilization.Geometric

/-- A stable distribution vanishes at an unstable test: the stable dual is the annihilator of the
kernel of the stable test quotient. -/
theorem apply_eq_zero_of_mem_stableDual {B : Tests.{u,v}} {s : B.Index → B.Index →₀ ℂ}
    {σ : Dist B} (hσ : σ ∈ stableDual B s) {f : B.Q} (hf : f ∈ stableKernel B s) : σ f = 0 :=
  (Submodule.mem_dualAnnihilator σ).1 hσ f hf

section Data

variable {A : Tests.{u,v}} {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A}

/-- The terms of Arthur's (3.6) for the Levi subgroups `L` other than the given one: the sum over
`L` and over the endoscopic data `L′` in `E_{M′}(L)` of the coefficient `ι_{M′}(L, L′)` times the
stable weighted integral `S^G_L(L′, ·)` at the stable germ `h^{L̃′}_{M̃′}`. -/
def stableLeviTerms {Λ : Type l} [Fintype Λ] {E : Λ → Type l} [∀ L, Fintype (E L)]
    (B : Tests.{u,v}) (weight : ∀ L, E L → ℂ) (T : ∀ L, E L → Tests.{u,v})
    (J : ∀ L e, Dist (T L e) →ₗ[ℂ] Dist B) (h : ∀ L e, Dist A →ₗ[ℂ] Dist (T L e)) :
    Dist A →ₗ[ℂ] Dist B :=
  ∑ L, ∑ e, weight L e • (J L e).comp (h L e)

theorem stableLeviTerms_apply {Λ : Type l} [Fintype Λ] {E : Λ → Type l} [∀ L, Fintype (E L)]
    (B : Tests.{u,v}) (weight : ∀ L, E L → ℂ) (T : ∀ L, E L → Tests.{u,v})
    (J : ∀ L e, Dist (T L e) →ₗ[ℂ] Dist B) (h : ∀ L e, Dist A →ₗ[ℂ] Dist (T L e))
    (τ : Dist A) (f : B.Q) :
    stableLeviTerms B weight T J h τ f = ∑ L, ∑ e, weight L e * J L e (h L e τ) f := by
  simp [stableLeviTerms, LinearMap.sum_apply]

/-- The stable germ data of Arthur, *A stable trace formula III*, (3.5)–(3.6) at one stable
class, in the distribution-valued form of Mœglin–Waldspurger II.2.4–II.2.6. Here `A` are the
stable tests of the endoscopic datum `M′` of the given Levi subgroup `M`, `F` the filter of
strongly regular indices near the class, and `g₀` a representative of its stable Shalika germ at
the class. The tests of the ambient group `G` are `B`, with stable rows `s`, semisimple parameters
`p` and the finite set `C` of classes over the given class. The stable weighted integral
`S = S^G_M(M′, ·)` has a germ expansion near the class: the top term (3.5), supported on `C`,
plus the term `S ∘ g₀` of `L = M`, plus the terms (3.6) of the Levi subgroups `L` in `Λ`, the
proper Levi subgroups of `G` that contain `M` properly. For such `L` the index `E L` lists the
endoscopic data `L′` in `E_{M′}(L)`, with coefficients `weight L L′ = ι_{M′}(L, L′)`, stable tests
`T L L′` of `L̃′`, stable germs `h L L′` and stable weighted integrals `J L L′ = S^G_L(L′, ·)`; the
predicate `IsLevi L L′` marks `L′ = L`, which can occur only if `M′ = M`, and then the test `test`
is unstable, as Arthur assumes for `M′ = M`. The function `φ` is near the class the stable regular
value at the test.

The last three fields are Arthur's comparisons on pp. 35–36: for `L′ ≠ L` the induction hypothesis
(1.3) makes `S^G_L(L′, ·, f)` vanish at the germs, for `L′ = L` the distributions `S^G_L(·, ·)` at
the germs are stable, and the top term vanishes at the test (by the descent formula, or for a
central class the elliptic germs and the parabolic orbital integrals). -/
structure StableWeightedGermData (hg : IsGerm A F g₀) (φ : A.Index → ℂ) where
  /-- The tests of the ambient group. -/
  B : Tests.{u,v}
  /-- The test function. -/
  test : B.Q
  /-- The semisimple parameters of the ambient group. -/
  Y : Type e
  [instY : TopologicalSpace Y]
  p : B.Index → Y
  /-- The classes of the ambient group over the given class. -/
  C : Set Y
  /-- The proximity filter on the stable distributions of the endoscopic datum. -/
  near : Filter (Dist A)
  tendsto : Tendsto A.eval F near
  /-- The stable weighted integral `S^G_M(M′, ·)`. -/
  S : Dist A →ₗ[ℂ] Dist B
  regular : φ =ᶠ[F] fun x => S (A.eval x) test
  /-- The stable rows of the ambient group. -/
  s : B.Index → B.Index →₀ ℂ
  /-- The Levi subgroups of `G` other than `G` that contain the given Levi subgroup properly. -/
  Λ : Type l
  [instΛ : Fintype Λ]
  /-- The endoscopic data `E_{M′}(L)`. -/
  E : Λ → Type l
  [instE : ∀ L, Fintype (E L)]
  /-- The coefficients `ι_{M′}(L, L′)`. -/
  weight : ∀ L, E L → ℂ
  /-- The stable tests of `L̃′`. -/
  T : ∀ L, E L → Tests.{u,v}
  /-- The stable weighted integrals `S^G_L(L′, ·)`. -/
  J : ∀ L e, Dist (T L e) →ₗ[ℂ] Dist B
  /-- The stable germs from the endoscopic datum `M′` to `L′`. -/
  h : ∀ L e, Dist A →ₗ[ℂ] Dist (T L e)
  /-- The endoscopic datum `L′` is `L` itself. -/
  IsLevi : ∀ L, E L → Prop
  /-- If some datum `L′` is `L` itself, the test is unstable: all its stable regular orbital
  integrals vanish. -/
  unstable : ∀ L e, IsLevi L e → test ∈ stableKernel B s
  /-- The stable germ at the ambient group. -/
  topGerm : Dist A →ₗ[ℂ] Dist B
  expansion :
    WeightedExpansion A B near p C S (S.comp g₀ + stableLeviTerms B weight T J h) topGerm
  endoscopic_vanish : ∀ L e, ¬ IsLevi L e → ∀ᶠ x in F, J L e (h L e (A.eval x)) test = 0
  levi_stable : ∀ L e, IsLevi L e → ∀ᶠ x in F, J L e (h L e (A.eval x)) ∈ stableDual B s
  top_vanish : ∀ᶠ x in F, topGerm (A.eval x) test = 0

attribute [instance] StableWeightedGermData.instY StableWeightedGermData.instΛ
  StableWeightedGermData.instE

/-- Arthur, *A stable trace formula III*, p. 36: every term of (3.6) for a Levi subgroup other
than the given one vanishes at the test near the class, by (1.3) if `L′ ≠ L` and by stability of
`S^G_L` and instability of the test if `L′ = L`. -/
theorem StableWeightedGermData.lower_vanish {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableWeightedGermData.{u,v,l,e} hg φ) (L : d.Λ) (e : d.E L) :
    ∀ᶠ x in F, d.J L e (d.h L e (A.eval x)) d.test = 0 := by
  by_cases hL : d.IsLevi L e
  · exact (d.levi_stable L e hL).mono fun x hx => apply_eq_zero_of_mem_stableDual hx (d.unstable L e hL)
  · exact d.endoscopic_vanish L e hL

/-- The singular stable difference of (3.7) on the stable local dual: the stable weighted integral
at the test. -/
def StableWeightedGermData.singular {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableWeightedGermData.{u,v,l,e} hg φ) : geometricAt A F →ₗ[ℂ] ℂ :=
  (Module.Dual.eval ℂ d.B.Q d.test).comp (d.S.comp (geometricAt A F).subtype)

@[simp]
theorem StableWeightedGermData.singular_apply {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableWeightedGermData.{u,v,l,e} hg φ) (τ : geometricAt A F) :
    d.singular τ = d.S τ d.test := by
  simp [StableWeightedGermData.singular]

/-- Arthur, *A stable trace formula III*, (3.5)–(3.7): near the class, the stable regular value is
the value of the singular stable difference at the germ, that is, the stable weighted integral at
the stable Shalika germ of the regular element. -/
theorem StableWeightedGermData.eventuallyEq {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableWeightedGermData.{u,v,l,e} hg φ) :
    φ =ᶠ[F] fun x => d.singular (germAt hg x) := by
  have e₁ := d.tendsto.eventually (d.expansion.2 d.test)
  have e₂ : ∀ᶠ x in F, ∀ L e, d.J L e (d.h L e (A.eval x)) d.test = 0 :=
    Filter.eventually_all.2 fun L => Filter.eventually_all.2 fun e => d.lower_vanish L e
  filter_upwards [d.regular, e₁, e₂, d.top_vanish] with x h₀ h₁ h₂ h₃
  rw [h₀, d.singular_apply, h₁, LinearMap.add_apply, LinearMap.add_apply, stableLeviTerms_apply,
    h₃, Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun e _ => by rw [h₂ L e, mul_zero]]
  simp [germAt]

/-- The top term vanishes near the class if, for every vector of a basis `bt` of the
distributions supported on the classes, either the coordinate of the top germ vanishes near the
class or the test vanishes at the vector. -/
theorem top_vanish_of_basis {B : Tests.{u,v}} {Y : Type e} [TopologicalSpace Y]
    {p : B.Index → Y} {C : Set Y} {D : Type k} [Fintype D]
    (bt : Module.Basis D ℂ (supportedOn B p C)) {top : Dist A →ₗ[ℂ] Dist B}
    (ht : LinearMap.range top ≤ supportedOn B p C) (test : B.Q)
    (hD : ∀ r, (∀ᶠ x in F, bt.repr ⟨top (A.eval x), ht ⟨A.eval x, rfl⟩⟩ r = 0) ∨
      (bt r : Dist B) test = 0) :
    ∀ᶠ x in F, top (A.eval x) test = 0 := by
  have hall : ∀ᶠ x in F, ∀ r, (bt r : Dist B) test ≠ 0 →
      bt.repr ⟨top (A.eval x), ht ⟨A.eval x, rfl⟩⟩ r = 0 := by
    refine Filter.eventually_all.2 fun r => ?_
    rcases hD r with h | h
    · exact h.mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x hx => absurd h hx
  filter_upwards [hall] with x hx
  set w : supportedOn B p C := ⟨top (A.eval x), ht ⟨A.eval x, rfl⟩⟩ with hw
  have hsum : (w : Dist B) test = ∑ r, bt.repr w r * (bt r : Dist B) test := by
    conv_lhs => rw [← bt.sum_repr w]
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
  refine hsum.trans (Finset.sum_eq_zero fun r _ => ?_)
  by_cases hr : (bt r : Dist B) test = 0
  · rw [hr, mul_zero]
  · rw [hx r hr, zero_mul]

/-- Arthur's case analysis for (3.5) on pp. 35–36, in terms of a basis `bt` of the distributions
supported on the classes: for every basis vector, either the coordinate of the top germ vanishes
near the class (the descent formula, or the elliptic germs at a central class), or the vector is a
stable distribution (where the unstable test vanishes), or the test vanishes at the vector (the
parabolic unipotent classes, for a cuspidal test). Then the top term vanishes near the class. -/
theorem top_vanish_of_stableBasis {B : Tests.{u,v}} {Y : Type e} [TopologicalSpace Y]
    {p : B.Index → Y} {C : Set Y} {D : Type k} [Fintype D]
    (bt : Module.Basis D ℂ (supportedOn B p C)) {top : Dist A →ₗ[ℂ] Dist B}
    (ht : LinearMap.range top ≤ supportedOn B p C) {s : B.Index → B.Index →₀ ℂ} {test : B.Q}
    (hf : test ∈ stableKernel B s)
    (hD : ∀ r, (∀ᶠ x in F, bt.repr ⟨top (A.eval x), ht ⟨A.eval x, rfl⟩⟩ r = 0) ∨
      (bt r : Dist B) ∈ stableDual B s ∨ (bt r : Dist B) test = 0) :
    ∀ᶠ x in F, top (A.eval x) test = 0 :=
  top_vanish_of_basis bt ht test fun r =>
    (hD r).imp_right fun h => h.elim (fun h => apply_eq_zero_of_mem_stableDual h hf) id

end Data

section Central

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w} {Z : Subgroup M} {ζ : Z →* Circle}
  {Y : Type s} [TopologicalSpace Y]

/-- Arthur, *A stable trace formula III*, Proposition 3.1(b), (b′) and (3.9) at a place, with a
central character, from the distribution-valued stable germ expansions. Here the orbital chart is
that of the stable orbital integrals, and the tests carry stable weighted germ data at every
class. Unlike `centralEpsilon_of_stableGerms`, this does not use the scalar stable cancellation
statement. At every class, the central component of `ε f` takes on the stable local dual the values
of the stable weighted integral at the test. -/
theorem centralEpsilon_of_stableWeightedGerms
    [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (O : OrbitalChart D ι) (hZ : IsCentralTranslation O Z ζ)
    {S : Set ι} (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i) {p : S → Y}
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    {hY : Y → B} (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (data : ∀ f c, StableWeightedGermData.{u,w,l,e} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = (data f c).S τ (data f c).test := by
  obtain ⟨h₁, h₂⟩ := centralEpsilon_construction O hZ hS P hloc hht hfin g hg Φ hΦ κ
    (fun c f => (data f c).singular) (fun f c => (data f c).eventuallyEq) bounded
  refine ⟨h₁, fun ε hε => ⟨(h₂ ε hε).1, fun f c τ => ?_⟩⟩
  rw [(h₂ ε hε).2 f c τ, StableWeightedGermData.singular_apply]

variable {O : OrbitalChart D ι} {S : Set ι} {p : S → Y}
  {hY : Y → B} {Hm : Type q} [AddCommGroup Hm] [Module ℂ Hm] {Γ : Type z}
  {orbital : Hm →ₗ[ℂ] (Γ → ℂ)}

/-- Arthur, *A stable trace formula III*, Proposition 3.1(b) and (b′) at a place, in the form of a
local representative on the Levi subgroup, without the scalar stable cancellation statement. The
germ data and their hypotheses are those of `centralEpsilon_of_stableWeightedGerms`. Suppose that
`a f γ` is the stable weighted integral `S^G_M(M′, γ, f)` of the data at the argument `dual γ`
(3.2), (3.2′), and that at the induced arguments the descent formula holds, with vanishing
coefficient `e` of the top Levi subgroup and with vanishing terms `Sl` of the other Levi
subgroups. Then every test `f` has a cuspidal representative: a test `y` of the Levi subgroup with
stable orbital values `a f`, cuspidal whenever `Cf f`. -/
theorem weighted_of_stableWeightedGerms
    [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hZ : IsCentralTranslation O Z ζ) (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (data : ∀ f c, StableWeightedGermData.{u,w,l,e} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K)
    (R : LeviRealization O Z ζ S p hY orbital)
    (a : H → Γ → ℂ)
    (ha : ∀ f γ, a f γ = (data f (R.pt γ)).S (R.dual γ) (data f (R.pt γ)).test)
    (cusp : Submodule ℂ Hm) (induced : Set Γ)
    (hcusp : ∀ y, (∀ γ ∈ induced, orbital y γ = 0) → y ∈ cusp)
    (Cf : H → Prop) {𝓛 : Type r} [Fintype 𝓛] (top : 𝓛) (e Sl : H → Γ → 𝓛 → ℂ)
    (descent : ∀ f, Cf f → ∀ γ ∈ induced, a f γ = ∑ L, e f γ L * Sl f γ L)
    (coeff : ∀ f, Cf f → ∀ γ ∈ induced, e f γ top = 0)
    (vanish : ∀ f, Cf f → ∀ γ ∈ induced, ∀ L, L ≠ top → Sl f γ L = 0) (f : H) :
    ∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp) := by
  obtain ⟨⟨ε, hε, -⟩, hall⟩ := centralEpsilon_of_stableWeightedGerms O hZ hS P hloc hht hfin g hg
    Φ hΦ κ data bounded
  refine R.exists_lift ε (fun c f => (data f c).singular) (fun f c τ => ?_) a (fun f γ => ?_)
    cusp induced hcusp Cf (fun f hf γ hγ => ?_) f
  · rw [(hall ε hε).2 f c τ, StableWeightedGermData.singular_apply]
  · rw [ha, StableWeightedGermData.singular_apply]
  · rw [descent f hf γ hγ]
    exact descent_sum_eq_zero top (e f γ) (Sl f γ) (coeff f hf γ hγ) (vanish f hf γ hγ)

/-- Arthur, *A stable trace formula III*, Proposition 3.1(a) at a place, in the form of a local
representative on the Levi subgroup, without the scalar cancellation statement. The germ data and
their hypotheses are those of `centralEpsilon_of_weightedGerms`. Suppose that `a f γ` is the
difference `I^E_M(γ, f) - I_M(γ, f)` of the endoscopic and the ordinary weighted integrals of the
data at the argument `dual γ` (3.1), and that at the induced arguments the descent formula holds,
with vanishing coefficient `d` of the top Levi subgroup and with the induction hypothesis
`Iε = Il` for the other Levi subgroups. Then every test `f` has a representative: a test `y` of
the Levi subgroup with orbital values `a f`, cuspidal whenever `Cf f`. -/
theorem weighted_of_weightedGerms
    [SMul Z ι] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (hZ : IsCentralTranslation O Z ζ) (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
    (P : OrbitalSpace (centralCompactTests O Z ζ S) p)
    (hloc : IsLocallyConstant hY) (hht : ∀ j : S, O.ht j = hY (p j))
    (hfin : ∀ c, FiniteDimensional ℂ (LocalTests (centralCompactTests O Z ζ S) (classFilter p c)))
    (g : Y → Dist (centralCompactTests O Z ζ S) →ₗ[ℂ] Dist (centralCompactTests O Z ζ S))
    (hg : ∀ c, IsGerm (centralCompactTests O Z ζ S) (classFilter p c) (g c))
    {H : Type t} [AddCommGroup H] [Module ℂ H] (Φ : H →ₗ[ℂ] (ι → ℂ))
    (hΦ : ∀ f (z : Z) i, Φ f (z • i) = (ζ z : ℂ)⁻¹ * Φ f i)
    (κ : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (data : ∀ f c, WeightedGermData.{u,w,l,e} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K)
    (R : LeviRealization O Z ζ S p hY orbital)
    (a : H → Γ → ℂ)
    (ha : ∀ f γ, a f γ = (data f (R.pt γ)).IE (R.dual γ) (data f (R.pt γ)).test -
      (data f (R.pt γ)).I (R.dual γ) (data f (R.pt γ)).test)
    (cusp : Submodule ℂ Hm) (induced : Set Γ)
    (hcusp : ∀ y, (∀ γ ∈ induced, orbital y γ = 0) → y ∈ cusp)
    (Cf : H → Prop) {𝓛 : Type r} [Fintype 𝓛] (top : 𝓛) (d Iε Il : H → Γ → 𝓛 → ℂ)
    (descent : ∀ f, Cf f → ∀ γ ∈ induced, a f γ = ∑ L, d f γ L * (Iε f γ L - Il f γ L))
    (coeff : ∀ f, Cf f → ∀ γ ∈ induced, d f γ top = 0)
    (induction : ∀ f, Cf f → ∀ γ ∈ induced, ∀ L, L ≠ top → Iε f γ L = Il f γ L) (f : H) :
    ∃ y, orbital y = a f ∧ (Cf f → y ∈ cusp) := by
  obtain ⟨⟨ε, hε, -⟩, hall⟩ := centralEpsilon_of_weightedGerms O hZ hS P hloc hht hfin g hg
    Φ hΦ κ data bounded
  refine R.exists_lift ε (fun c f => (data f c).singular) (fun f c τ => ?_) a (fun f γ => ?_)
    cusp induced hcusp Cf (fun f hf γ hγ => ?_) f
  · rw [(hall ε hε).2 f c τ, WeightedGermData.singular_apply]
  · rw [ha, WeightedGermData.singular_apply]
  · rw [descent f hf γ hγ]
    exact descent_sum_eq_zero top (d f γ) (fun L => Iε f γ L - Il f γ L) (coeff f hf γ hγ)
      fun L hL => sub_eq_zero.mpr (induction f hf γ hγ L hL)

end Central

end Langlands.Stabilization.Geometric
