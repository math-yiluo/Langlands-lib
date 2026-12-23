import Langlands.Stabilization.Geometric.LocalCentralEpsilon
import Langlands.Stabilization.Geometric.LocalCancellation

/-! # Arthur's Proposition 3.1 at a place, from the germ cancellations -/

noncomputable section
open Filter
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.TraceFormula.Ordinary

set_option autoImplicit false

universe u v w s t l k z

namespace Langlands.Stabilization.Geometric

section Data

variable {A : Tests.{u,v}} {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A}

/-- The ordinary germ data of Arthur, *A stable trace formula III*, (3.3)–(3.4) at one class,
for a regular difference `φ`. The Levi subgroups are indexed by `Λ`, with `m` the given Levi and
`a` the ambient group, and `R l` indexes the germs at the Levi `l`. The function `φ` is near the
class the difference of the endoscopic and the ordinary germ expansions; the germs at `m` are the
Shalika coordinates in a basis of the local dual indexed by the rational classes; the germs and
coefficients satisfy the comparisons of the cancellation statement: agreement of the germs for
the proper Levi subgroups other than `m` (induction), of the coefficients for the Levi subgroups
other than `m` and `a`, and of the top coefficients; and for the ambient group, agreement of the
germs off the centre (descent), and on the centre agreement of the elliptic germs and vanishing
of the parabolic coefficients. -/
structure OrdinaryGermData (hg : IsGerm A F g₀) (φ : A.Index → ℂ) where
  /-- The Levi subgroups containing the given one. -/
  Λ : Type l
  [instΛ : Fintype Λ]
  /-- The given Levi subgroup. -/
  m : Λ
  /-- The ambient group. -/
  a : Λ
  m_ne_a : m ≠ a
  /-- The germs at each Levi subgroup. -/
  R : Λ → Type k
  [instR : ∀ l, Fintype (R l)]
  /-- The rational classes among the germs at `m`. -/
  rational : Finset (R m)
  /-- A basis of the local dual indexed by the rational classes. -/
  basis : Module.Basis rational ℂ (geometricAt A F)
  /-- Whether the class is central. -/
  central : Prop
  /-- The elliptic germs of the ambient group. -/
  ell : Set (R a)
  /-- The ordinary germs. -/
  germ : ∀ l, R l → A.Index → ℂ
  /-- The endoscopic germs. -/
  germE : ∀ l, R l → A.Index → ℂ
  /-- The ordinary coefficients. -/
  coeff : ∀ l, R l → ℂ
  /-- The endoscopic coefficients. -/
  coeffE : ∀ l, R l → ℂ
  expansion : φ =ᶠ[F] fun x => ∑ l, ∑ r, (germE l r x * coeffE l r - germ l r x * coeff l r)
  shalika : ∀ r : rational, germ m r =ᶠ[F] fun x => Ordinary.Local.shalikaCoord basis hg x r
  proper_germ : ∀ l, l ≠ a → ∀ r, germE l r =ᶠ[F] germ l r
  rational_germ : ∀ r, r ∉ rational → germ m r =ᶠ[F] 0
  larger_coeff : ∀ l, l ≠ m → l ≠ a → ∀ r, coeffE l r = coeff l r
  top_coeff : ∀ r, coeffE a r = coeff a r
  noncentral_germ : ¬central → ∀ r, germE a r =ᶠ[F] germ a r
  elliptic_germ : central → ∀ r ∈ ell, germE a r =ᶠ[F] germ a r
  parabolic_coeff : central → ∀ r ∉ ell, coeff a r = 0

attribute [instance] OrdinaryGermData.instΛ OrdinaryGermData.instR

/-- The singular difference of (3.4): the linear form on the local dual taking the basis vector
of a rational class `r` to the difference `c^E_M(r) - c_M(r)` of the coefficients at the Levi. -/
def OrdinaryGermData.singular {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : OrdinaryGermData.{u,v,l,k} hg φ) : geometricAt A F →ₗ[ℂ] ℂ :=
  singularForm d.basis fun r => d.coeffE d.m r - d.coeff d.m r

theorem OrdinaryGermData.singular_basis {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : OrdinaryGermData.{u,v,l,k} hg φ) (r : d.rational) :
    d.singular (d.basis r) = d.coeffE d.m r - d.coeff d.m r :=
  singularForm_basis d.basis _ r

/-- Arthur, *A stable trace formula III*, (3.3)–(3.4): under the ordinary cancellation, the
regular difference is near the class the value of the singular difference at the germ. -/
theorem OrdinaryGermData.eventuallyEq
    (hC : Ordinary.Local.OrdinaryGermCancellationStatement.{v,l,k}) {hg : IsGerm A F g₀}
    {φ : A.Index → ℂ} (d : OrdinaryGermData.{u,v,l,k} hg φ) :
    φ =ᶠ[F] fun x => d.singular (germAt hg x) :=
  ordinary_expansion hC hg d.Λ d.m d.a d.m_ne_a d.R d.rational d.basis d.central d.ell d.germ
    d.germE d.coeff d.coeffE φ d.expansion d.shalika d.proper_germ d.rational_germ
    d.larger_coeff d.top_coeff d.noncentral_germ d.elliptic_germ d.parabolic_coeff

/-- The stable germ data of Arthur, *A stable trace formula III*, (3.5)–(3.7) at one class, for
a stable regular difference `φ`. The germs `h d` and coefficients `τ d`, indexed by `D`, are
those of the stable distribution of the ambient group (3.5); the Levi subgroups `Λ` carry their
elliptic endoscopic data `E l`, and the germs `k l e` and coefficients `s l e` of the datum `e`
are indexed by `S l e` (3.6). The given Levi `m` has the single datum `e₀`, of weight one, whose
germs are the Shalika coordinates in a basis of the stable local dual. The remaining fields are
the hypotheses of the stable cancellation: descent off the centre, the elliptic and parabolic
alternatives on the centre, vanishing of the stable coefficients on unstable tests, and the
vanishing of the coefficients of the other Levi subgroups. -/
structure StableGermData (hg : IsGerm A F g₀) (φ : A.Index → ℂ) where
  /-- The germs of the ambient stable distribution. -/
  D : Type k
  [instD : Fintype D]
  /-- Whether the class is central. -/
  central : Prop
  /-- Whether the endoscopic datum is the maximal one. -/
  maximal : Prop
  /-- Whether the test is unstable. -/
  unstable : Prop
  /-- The elliptic germs. -/
  ell : Set D
  /-- The stable germs. -/
  stable : Set D
  /-- The germs of the ambient stable distribution. -/
  h : D → A.Index → ℂ
  /-- The coefficients of the ambient stable distribution. -/
  τ : D → ℂ
  /-- The Levi subgroups containing the given one. -/
  Λ : Type l
  [instΛ : Fintype Λ]
  /-- The given Levi subgroup. -/
  m : Λ
  /-- The elliptic endoscopic data of each Levi subgroup. -/
  E : Λ → Type z
  [instE : ∀ l, Fintype (E l)]
  /-- The datum of the given Levi subgroup. -/
  e₀ : E m
  /-- Whether a datum is the principal one. -/
  principal : ∀ l, E l → Prop
  /-- The weight of a datum. -/
  weight : ∀ l, E l → ℂ
  /-- The germs of each datum. -/
  S : ∀ l, E l → Type k
  [instS : ∀ l e, Fintype (S l e)]
  /-- A basis of the stable local dual indexed by the germs of `e₀`. -/
  basis : Module.Basis (S m e₀) ℂ (geometricAt A F)
  /-- The germs of the data. -/
  germ : ∀ l e, S l e → A.Index → ℂ
  /-- The coefficients of the data. -/
  coeff : ∀ l e, S l e → ℂ
  expansion : φ =ᶠ[F] fun x =>
    (∑ d, h d x * τ d) + ∑ l, ∑ e, ∑ r, weight l e * germ l e r x * coeff l e r
  shalika : ∀ r, germ m e₀ r =ᶠ[F] fun x => Ordinary.Local.shalikaCoord basis hg x r
  maximal_unstable : maximal → unstable
  noncentral_germ : ¬central → ∀ d, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0
  elliptic_germ : central → ∀ d ∈ ell, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0
  parabolic_coeff : central → ∀ d ∉ ell, τ d = 0
  stable_coeff : unstable → ∀ d ∈ stable, τ d = 0
  principal_maximal : ∀ l, l ≠ m → ∀ e, principal l e → maximal
  nonprincipal_coeff : ∀ l, l ≠ m → ∀ e, ¬principal l e → ∀ r, coeff l e r = 0
  principal_coeff : ∀ l, l ≠ m → ∀ e, principal l e → unstable → ∀ r, coeff l e r = 0
  unique_datum : ∀ e : E m, e = e₀
  weight_one : weight m e₀ = 1

attribute [instance] StableGermData.instD StableGermData.instΛ StableGermData.instE
  StableGermData.instS

/-- The singular stable difference of (3.7): the linear form on the stable local dual taking the
basis vector `r` to the coefficient of the datum of the given Levi subgroup. -/
def StableGermData.singular {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableGermData.{u,v,l,k,z} hg φ) : geometricAt A F →ₗ[ℂ] ℂ :=
  singularForm d.basis (d.coeff d.m d.e₀)

theorem StableGermData.singular_basis {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : StableGermData.{u,v,l,k,z} hg φ) (r : d.S d.m d.e₀) :
    d.singular (d.basis r) = d.coeff d.m d.e₀ r :=
  singularForm_basis d.basis _ r

/-- Arthur, *A stable trace formula III*, (3.5)–(3.7): under the stable cancellation, the
stable regular difference is near the class the value of the singular difference at the
germ. -/
theorem StableGermData.eventuallyEq
    (hC : Ordinary.Local.StableGermCancellationStatement.{v,l,k,z}) {hg : IsGerm A F g₀}
    {φ : A.Index → ℂ} (d : StableGermData.{u,v,l,k,z} hg φ) :
    φ =ᶠ[F] fun x => d.singular (germAt hg x) :=
  stable_expansion hC hg d.D d.central d.maximal d.unstable d.ell d.stable d.h d.τ d.Λ d.m d.E
    d.e₀ d.principal d.weight d.S d.basis d.germ d.coeff φ d.expansion d.shalika
    d.maximal_unstable d.noncentral_germ d.elliptic_germ d.parabolic_coeff d.stable_coeff
    d.principal_maximal d.nonprincipal_coeff d.principal_coeff d.unique_datum d.weight_one

end Data

section Central

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w} {Z : Subgroup M} {ζ : Z →* Circle}
  {Y : Type s} [TopologicalSpace Y]

/-- Arthur, *A stable trace formula III*, Proposition 3.1(a) and (3.8) at a place, with a central
character, from the ordinary cancellation (3.3)–(3.4). If at every class and every test the
regular difference `Φ f` carries ordinary germ data, there is a unique linear map `ε` into the
equivariant almost compact orbital classes whose values are `Φ f` at every class. Moreover
`ε f + κ f` has compact support modulo `Z`, and at every class the central component of `ε f`
takes on the local dual the values of the singular difference `c^E_M - c_M`. -/
theorem centralEpsilon_of_ordinaryGerms
    (hC : Ordinary.Local.OrdinaryGermCancellationStatement.{w,l,k})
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
    (data : ∀ f c, OrdinaryGermData.{u,w,l,k} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = (data f c).singular τ :=
  centralEpsilon_construction O hZ hS P hloc hht hfin g hg Φ hΦ κ
    (fun c f => (data f c).singular) (fun f c => (data f c).eventuallyEq hC) bounded

/-- Arthur, *A stable trace formula III*, Proposition 3.1(b), (b′) and (3.9) at a place, with a
central character, from the stable cancellation (3.5)–(3.7). Here the orbital chart is that of
the stable orbital integrals, and the tests carry stable germ data at every class. -/
theorem centralEpsilon_of_stableGerms
    (hC : Ordinary.Local.StableGermCancellationStatement.{w,l,k,z})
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
    (data : ∀ f c, StableGermData.{u,w,l,k,z} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) = (data f c).singular τ :=
  centralEpsilon_construction O hZ hS P hloc hht hfin g hg Φ hΦ κ
    (fun c f => (data f c).singular) (fun f c => (data f c).eventuallyEq hC) bounded

end Central

end Langlands.Stabilization.Geometric

#check @Langlands.Stabilization.Geometric.OrdinaryGermData.singular
#check @Langlands.Stabilization.Geometric.centralEpsilon_of_ordinaryGerms
#check @Langlands.Stabilization.Geometric.centralEpsilon_of_stableGerms
