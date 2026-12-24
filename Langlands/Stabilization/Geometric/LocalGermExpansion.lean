import Langlands.Stabilization.Geometric.LocalCentralCancellation
import Langlands.Stabilization.Local.Weighted.WeightedGermStatement

/-! # Germ data at a class from the distribution-valued weighted germ expansions -/

noncomputable section
open Filter Topology
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Local.HeightChart

set_option autoImplicit false

universe u v w s t l k e x

namespace Langlands.Stabilization.Geometric

section Coordinates

variable {A T B : Tests.{u,v}}

/-- A distribution in a space with a finite basis, sent by a linear map to the distributions of
`B` and evaluated on a test, is the sum over the basis of its coordinates times the values of the
basis vectors. -/
theorem apply_eq_sum_repr {W : Submodule ℂ (Dist T)} {R : Type k} [Fintype R]
    (b : Module.Basis R ℂ W) (J : Dist T →ₗ[ℂ] Dist B) (w : W) (f : B.Q) :
    J w f = ∑ r, b.repr w r * J (b r) f := by
  conv_lhs => rw [← b.sum_repr w]
  rw [Submodule.coe_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- A distribution in a space with a finite basis, evaluated on a test, is the sum over the basis
of its coordinates times the values of the basis vectors. -/
theorem coe_apply_eq_sum_repr {W : Submodule ℂ (Dist T)} {R : Type k} [Fintype R]
    (b : Module.Basis R ℂ W) (w : W) (f : T.Q) :
    (w : Dist T) f = ∑ r, b.repr w r * (b r : Dist T) f :=
  apply_eq_sum_repr b LinearMap.id w f

/-- The coordinates in the basis `b` of the image under `h` of the regular evaluation at `x`. -/
def regularCoord {W : Submodule ℂ (Dist T)} {R : Type k} (b : Module.Basis R ℂ W)
    {h : Dist A →ₗ[ℂ] Dist T} (hh : LinearMap.range h ≤ W) (x : A.Index) (r : R) : ℂ :=
  b.repr ⟨h (A.eval x), hh ⟨A.eval x, rfl⟩⟩ r

theorem regularCoord_congr {W : Submodule ℂ (Dist T)} {R : Type k} (b : Module.Basis R ℂ W)
    {h h' : Dist A →ₗ[ℂ] Dist T} (hh : LinearMap.range h ≤ W) (hh' : LinearMap.range h' ≤ W)
    {x : A.Index} (hx : h (A.eval x) = h' (A.eval x)) (r : R) :
    regularCoord b hh x r = regularCoord b hh' x r :=
  congrArg (fun w => b.repr w r) (Subtype.ext hx)

end Coordinates

section Filters

variable (A : Tests.{u,v}) {Y : Type w} [TopologicalSpace Y] (p : A.Index → Y)

theorem supportedOn_mono {U V : Set Y} (h : U ⊆ V) : supportedOn A p U ≤ supportedOn A p V := by
  unfold supportedOn geometric
  exact iSup_le fun c => le_iSup_of_le (⟨c.1, h c.2⟩ : V) le_rfl

theorem eval_mem_supportedOn {U : Set Y} {x : A.Index} (hx : p x ∈ U) :
    A.eval x ∈ supportedOn A p U := by
  unfold supportedOn geometric
  exact Submodule.mem_iSup_of_mem (⟨p x, hx⟩ : U) (eval_mem_geometricAt (q := p) x)

/-- Regular evaluations at indices near a set of classes are near the classes in the sense of
`nearClasses`. -/
theorem tendsto_eval_nearClasses (C : Set Y) :
    Tendsto A.eval (regularNear A p C) (nearClasses A p C) := by
  intro S hS
  rw [nearClasses, Filter.mem_lift'_sets fun _ _ h _ hx => supportedOn_mono A p h hx] at hS
  obtain ⟨U, hU, hUS⟩ := hS
  exact Filter.mem_map.2 <| Filter.mem_of_superset (Filter.preimage_mem_comap hU) fun x (hx : p x ∈ U) =>
    show A.eval x ∈ S from hUS (eval_mem_supportedOn A p hx)

theorem classFilter_le_regularNear {C : Set Y} {c : Y} (hc : c ∈ C) :
    classFilter p c ≤ regularNear A p C :=
  Filter.comap_mono (nhds_le_nhdsSet hc)

/-- Regular evaluations at indices near a class are near every set of classes containing it. -/
theorem tendsto_eval_classFilter {C : Set Y} {c : Y} (hc : c ∈ C) :
    Tendsto A.eval (classFilter p c) (nearClasses A p C) :=
  (tendsto_eval_nearClasses A p C).mono_left (classFilter_le_regularNear A p hc)

end Filters

/-- The germ expansions in `WeightedGermData` come from the extraction law of
Mœglin–Waldspurger II.2.3 and II.2.6, applied to one weighted integral at a time: locality gives
the expansion with the projection representative. -/
theorem weightedExpansion_of_locality (hW : WeightedGermLaws.{u,v,w,x}) {A B : Tests.{u,v}}
    (F : Filter (Dist A)) {Y : Type w} [TopologicalSpace Y] (p : B.Index → Y) {C : Set Y}
    (hC : C.Finite) (I P : Dist A →ₗ[ℂ] Dist B) (h : WeightedLocality A B F p C I P) :
    WeightedExpansion A B F p C I P (weightedProjection A B p C I P) :=
  (hW A B F Y p C hC I P).2.1 h

section Data

variable {A : Tests.{u,v}} {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A}

/-- The germ data of Arthur, *A stable trace formula III*, (3.3) at one class of the Levi
subgroup `M`, in the distribution-valued form of Mœglin–Waldspurger II.2.3 and II.2.6. Here `A`
are the tests of `M`, `F` the filter of regular indices near the class, and `g₀` a representative
of the ordinary Shalika germ of `M` at the class. The tests of the ambient group are `B`, with
semisimple parameters `p` and the finite set `C` of classes over the given class. The ordinary and
endoscopic weighted integrals `I` and `IE` have germ expansions near the class: the top term,
supported on `C`, plus the term of `M` through its germ, plus the terms of the Levi subgroups `T l`
strictly between `M` and the ambient group. The function `φ` is near the class the difference of
the regular values at the test `test`. The last four fields are the comparisons used by Arthur on
p. 31: agreement of the germs at `M` and at the Levi subgroups strictly between (the induction
hypothesis (1.2)), agreement of the weighted integrals of those Levi subgroups on the germs (the
induction hypothesis (1.3)), and cancellation of the top terms (descent, or for a central class
the elliptic germs and the vanishing of the parabolic orbital integrals). -/
structure WeightedGermData (hg : IsGerm A F g₀) (φ : A.Index → ℂ) where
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
  /-- The proximity filter on the distributions of `M`. -/
  near : Filter (Dist A)
  tendsto : Tendsto A.eval F near
  /-- The ordinary weighted integral. -/
  I : Dist A →ₗ[ℂ] Dist B
  /-- The endoscopic weighted integral. -/
  IE : Dist A →ₗ[ℂ] Dist B
  regular : φ =ᶠ[F] fun x => IE (A.eval x) test - I (A.eval x) test
  /-- The Levi subgroups strictly between `M` and the ambient group. -/
  ι : Type l
  [instι : Fintype ι]
  T : ι → Tests.{u,v}
  /-- The ordinary and endoscopic weighted integrals of the Levi subgroups. -/
  J : ∀ i, Dist (T i) →ₗ[ℂ] Dist B
  JE : ∀ i, Dist (T i) →ₗ[ℂ] Dist B
  /-- The ordinary and endoscopic germs from `M` to the Levi subgroups. -/
  h : ∀ i, Dist A →ₗ[ℂ] Dist (T i)
  hE : ∀ i, Dist A →ₗ[ℂ] Dist (T i)
  /-- The endoscopic germ at `M`. -/
  gE : Dist A →ₗ[ℂ] Dist A
  /-- The ordinary and endoscopic germs at the ambient group. -/
  topGerm : Dist A →ₗ[ℂ] Dist B
  topGermE : Dist A →ₗ[ℂ] Dist B
  expansion : WeightedExpansion A B near p C I (I.comp g₀ + properLeviTerms A B T J h) topGerm
  expansionE :
    WeightedExpansion A B near p C IE (IE.comp gE + properLeviTerms A B T JE hE) topGermE
  levi_germ : ∀ᶠ x in F, gE (A.eval x) = g₀ (A.eval x)
  proper_germ : ∀ i, ∀ᶠ x in F, hE i (A.eval x) = h i (A.eval x)
  proper_coeff : ∀ i, ∀ᶠ x in F, JE i (h i (A.eval x)) test = J i (h i (A.eval x)) test
  top_cancel : ∀ᶠ x in F, topGermE (A.eval x) test = topGerm (A.eval x) test

attribute [instance] WeightedGermData.instY WeightedGermData.instι

/-- The singular difference of (3.4) on the local dual of `M`: the difference of the endoscopic
and the ordinary weighted integrals at the test. -/
def WeightedGermData.singular {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : WeightedGermData.{u,v,l,e} hg φ) : geometricAt A F →ₗ[ℂ] ℂ :=
  (Module.Dual.eval ℂ d.B.Q d.test).comp ((d.IE - d.I).comp (geometricAt A F).subtype)

@[simp]
theorem WeightedGermData.singular_apply {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : WeightedGermData.{u,v,l,e} hg φ) (τ : geometricAt A F) :
    d.singular τ = d.IE τ d.test - d.I τ d.test := by
  simp [WeightedGermData.singular]

/-- Arthur, *A stable trace formula III*, (3.3)–(3.4): near the class, the regular difference is
the value of the singular difference at the germ, that is, the difference of the endoscopic and the
ordinary weighted integrals at the Shalika germ of the regular element. -/
theorem WeightedGermData.eventuallyEq {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : WeightedGermData.{u,v,l,e} hg φ) : φ =ᶠ[F] fun x => d.singular (germAt hg x) := by
  have e₁ := d.tendsto.eventually (d.expansion.2 d.test)
  have e₂ := d.tendsto.eventually (d.expansionE.2 d.test)
  filter_upwards [d.regular, e₁, e₂, d.levi_germ, Filter.eventually_all.2 d.proper_germ,
    Filter.eventually_all.2 d.proper_coeff, d.top_cancel] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₀, d.singular_apply, h₁, h₂]
  simp only [germAt, properLeviTerms, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply]
  have hs : ∑ i, d.JE i (d.hE i (A.eval x)) d.test = ∑ i, d.J i (d.h i (A.eval x)) d.test :=
    Finset.sum_congr rfl fun i _ => by rw [h₄ i, h₅ i]
  rw [hs, h₃, h₆]
  ring

/-- For a central class: if the coordinates of the endoscopic and ordinary top germs agree near
the class at the elliptic basis vectors `ell`, and the test vanishes at the other basis vectors,
then the top terms cancel. This is Arthur's argument on p. 31, with the basis `bt` of the
distributions supported on the classes. -/
theorem top_cancel_of_central {B : Tests.{u,v}} {Y : Type e} [TopologicalSpace Y]
    {p : B.Index → Y} {C : Set Y} {Rt : Type k} [Fintype Rt]
    (bt : Module.Basis Rt ℂ (supportedOn B p C)) {top topE : Dist A →ₗ[ℂ] Dist B}
    (ht : LinearMap.range top ≤ supportedOn B p C) (htE : LinearMap.range topE ≤ supportedOn B p C)
    (test : B.Q) (ell : Set Rt)
    (elliptic : ∀ r ∈ ell, (fun x => regularCoord bt htE x r) =ᶠ[F] fun x => regularCoord bt ht x r)
    (parabolic : ∀ r ∉ ell, (bt r : Dist B) test = 0) :
    ∀ᶠ x in F, topE (A.eval x) test = top (A.eval x) test := by
  have hall : ∀ᶠ x in F, ∀ r, r ∈ ell → regularCoord bt htE x r = regularCoord bt ht x r := by
    refine Filter.eventually_all.2 fun r => ?_
    by_cases hr : r ∈ ell
    · exact (elliptic r hr).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hr
  filter_upwards [hall] with x hx
  rw [coe_apply_eq_sum_repr bt ⟨topE (A.eval x), htE ⟨A.eval x, rfl⟩⟩,
    coe_apply_eq_sum_repr bt ⟨top (A.eval x), ht ⟨A.eval x, rfl⟩⟩]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ ell
  · exact congrArg (· * _) (hx r hr)
  · rw [parabolic r hr, mul_zero, mul_zero]

end Data

section Ordinary

variable {A : Tests.{u,v}} {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A}

/-- The index types of the germs: `none` is the ambient group, `some none` the Levi subgroup `M`,
and `some (some i)` the Levi subgroups strictly between. -/
def leviGermIndex {ι : Type l} (Rt ρ : Type k) (R : ι → Type k) : Option (Option ι) → Type k
  | none => Rt
  | some none => ρ
  | some (some i) => R i

/-- The finiteness of the germ index types. -/
instance leviGermIndexFintype {ι : Type l} {Rt ρ : Type k} {R : ι → Type k} [Fintype Rt] [Fintype ρ]
    [∀ i, Fintype (R i)] : ∀ j, Fintype (leviGermIndex Rt ρ R j)
  | none => inferInstanceAs (Fintype Rt)
  | some none => inferInstanceAs (Fintype ρ)
  | some (some i) => inferInstanceAs (Fintype (R i))

/-- The ordinary germ data of (3.3)–(3.4) in the scalar form of `OrdinaryGermData`, from the
distribution-valued data and bases: `b₀` of the local dual of `M` at the class, `bt` of the
distributions of the ambient group supported on the classes `C`, and `b i` of spaces `W i`
containing the germs at the Levi subgroups strictly between. The germs are the coordinates in these
bases of the images of the regular evaluations, and the coefficients are the values of the weighted
integrals at the basis vectors; at `M` the germs are the Shalika coordinates in `b₀`. The
endoscopic germs at the Levi subgroups other than the ambient group are taken to be the ordinary
ones: they agree with them near the class by `levi_germ` and `proper_germ`, which enter the
expansion. The rational classes are all the basis vectors of `b₀`. -/
def WeightedGermData.toOrdinary {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : WeightedGermData.{u,v,l,e} hg φ) {ρ : Type k} [Fintype ρ]
    (b₀ : Module.Basis ρ ℂ (geometricAt A F)) {Rt : Type k} [Fintype Rt]
    (bt : Module.Basis Rt ℂ (supportedOn d.B d.p d.C)) {W : ∀ i, Submodule ℂ (Dist (d.T i))}
    {R : d.ι → Type k} [∀ i, Fintype (R i)] (b : ∀ i, Module.Basis (R i) ℂ (W i))
    (hh : ∀ i, LinearMap.range (d.h i) ≤ W i)
    (hcoeff : ∀ i r, d.JE i (b i r) d.test = d.J i (b i r) d.test)
    (central : Prop) (ell : Set Rt)
    (noncentral : ¬central → ∀ᶠ x in F, d.topGermE (A.eval x) = d.topGerm (A.eval x))
    (elliptic : central → ∀ r ∈ ell, (fun x => regularCoord bt d.expansionE.1 x r) =ᶠ[F]
      fun x => regularCoord bt d.expansion.1 x r)
    (parabolic : central → ∀ r ∉ ell, (bt r : Dist d.B) d.test = 0) :
    OrdinaryGermData.{u,v,l,k} hg φ where
  Λ := Option (Option d.ι)
  m := some none
  a := none
  m_ne_a := Option.some_ne_none _
  R := leviGermIndex Rt ρ R
  instR := leviGermIndexFintype
  rational := (Finset.univ : Finset ρ)
  basis := b₀.reindex (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  central := central
  ell := ell
  germ := fun j => match j with
    | none => fun r x => regularCoord bt d.expansion.1 x r
    | some none => fun r x => Ordinary.Local.shalikaCoord b₀ hg x r
    | some (some i) => fun r x => regularCoord (b i) (hh i) x r
  germE := fun j => match j with
    | none => fun r x => regularCoord bt d.expansionE.1 x r
    | some none => fun r x => Ordinary.Local.shalikaCoord b₀ hg x r
    | some (some i) => fun r x => regularCoord (b i) (hh i) x r
  coeff := fun j => match j with
    | none => fun r => (bt r : Dist d.B) d.test
    | some none => fun r => d.I (b₀ r) d.test
    | some (some i) => fun r => d.J i (b i r) d.test
  coeffE := fun j => match j with
    | none => fun r => (bt r : Dist d.B) d.test
    | some none => fun r => d.IE (b₀ r) d.test
    | some (some i) => fun r => d.JE i (b i r) d.test
  expansion := by
    have e₁ := d.tendsto.eventually (d.expansion.2 d.test)
    have e₂ := d.tendsto.eventually (d.expansionE.2 d.test)
    filter_upwards [d.regular, e₁, e₂, d.levi_germ, Filter.eventually_all.2 d.proper_germ]
      with x h₀ h₁ h₂ h₃ h₄
    rw [Fintype.sum_option, Fintype.sum_option]
    show φ x = ∑ r : Rt, (regularCoord bt d.expansionE.1 x r * (bt r : Dist d.B) d.test -
        regularCoord bt d.expansion.1 x r * (bt r : Dist d.B) d.test) +
      (∑ r : ρ, (Ordinary.Local.shalikaCoord b₀ hg x r * d.IE (b₀ r) d.test -
        Ordinary.Local.shalikaCoord b₀ hg x r * d.I (b₀ r) d.test) +
      ∑ i, ∑ r : R i, (regularCoord (b i) (hh i) x r * d.JE i (b i r) d.test -
        regularCoord (b i) (hh i) x r * d.J i (b i r) d.test))
    rw [h₀, h₁, h₂]
    simp only [properLeviTerms, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply]
    rw [h₃]
    have hs : ∀ i, d.JE i (d.hE i (A.eval x)) d.test =
        ∑ r, regularCoord (b i) (hh i) x r * d.JE i (b i r) d.test := fun i => by
      rw [h₄ i]
      exact apply_eq_sum_repr (b i) (d.JE i) ⟨_, hh i ⟨A.eval x, rfl⟩⟩ d.test
    have hs' : ∀ i, d.J i (d.h i (A.eval x)) d.test =
        ∑ r, regularCoord (b i) (hh i) x r * d.J i (b i r) d.test := fun i =>
      apply_eq_sum_repr (b i) (d.J i) ⟨_, hh i ⟨A.eval x, rfl⟩⟩ d.test
    have ht : d.topGerm (A.eval x) d.test =
        ∑ r, regularCoord bt d.expansion.1 x r * (bt r : Dist d.B) d.test :=
      coe_apply_eq_sum_repr bt ⟨d.topGerm (A.eval x), d.expansion.1 ⟨A.eval x, rfl⟩⟩ d.test
    have htE : d.topGermE (A.eval x) d.test =
        ∑ r, regularCoord bt d.expansionE.1 x r * (bt r : Dist d.B) d.test :=
      coe_apply_eq_sum_repr bt ⟨d.topGermE (A.eval x), d.expansionE.1 ⟨A.eval x, rfl⟩⟩ d.test
    have hm : d.I (g₀ (A.eval x)) d.test =
        ∑ r, Ordinary.Local.shalikaCoord b₀ hg x r * d.I (b₀ r) d.test :=
      apply_eq_sum_repr b₀ d.I ⟨g₀ (A.eval x), hg.1 ⟨A.eval x, rfl⟩⟩ d.test
    have hmE : d.IE (g₀ (A.eval x)) d.test =
        ∑ r, Ordinary.Local.shalikaCoord b₀ hg x r * d.IE (b₀ r) d.test :=
      apply_eq_sum_repr b₀ d.IE ⟨g₀ (A.eval x), hg.1 ⟨A.eval x, rfl⟩⟩ d.test
    rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_congr rfl fun i _ => hs' i, ht, htE, hm,
      hmE]
    simp only [Finset.sum_sub_distrib]
    ring
  shalika := fun r => Filter.Eventually.of_forall fun x => by
    show Ordinary.Local.shalikaCoord b₀ hg x r.1 = _
    exact (Module.Basis.repr_reindex_apply (b := b₀)
      (e := (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := ρ))).symm) (x := _) (i' := r)).symm
  proper_germ := by
    rintro (_ | (_ | i)) hj r
    · exact absurd rfl hj
    · exact Filter.EventuallyEq.rfl
    · exact Filter.EventuallyEq.rfl
  rational_germ := fun r hr => absurd (Finset.mem_univ r) hr
  larger_coeff := by
    rintro (_ | (_ | i)) h₁ h₂ r
    · exact absurd rfl h₂
    · exact absurd rfl h₁
    · exact hcoeff i r
  top_coeff := fun _ => rfl
  noncentral_germ := fun hc r =>
    (noncentral hc).mono fun _ hx => regularCoord_congr bt _ _ hx r
  elliptic_germ := elliptic
  parabolic_coeff := parabolic

/-- The singular difference of the scalar data is that of the distribution-valued data, the
difference of the endoscopic and the ordinary weighted integrals at the test. In particular it does
not depend on the bases. -/
theorem WeightedGermData.toOrdinary_singular {hg : IsGerm A F g₀} {φ : A.Index → ℂ}
    (d : WeightedGermData.{u,v,l,e} hg φ) {ρ : Type k} [Fintype ρ]
    (b₀ : Module.Basis ρ ℂ (geometricAt A F)) {Rt : Type k} [Fintype Rt]
    (bt : Module.Basis Rt ℂ (supportedOn d.B d.p d.C)) {W : ∀ i, Submodule ℂ (Dist (d.T i))}
    {R : d.ι → Type k} [∀ i, Fintype (R i)] (b : ∀ i, Module.Basis (R i) ℂ (W i))
    (hh : ∀ i, LinearMap.range (d.h i) ≤ W i)
    (hcoeff : ∀ i r, d.JE i (b i r) d.test = d.J i (b i r) d.test)
    (central : Prop) (ell : Set Rt)
    (noncentral : ¬central → ∀ᶠ x in F, d.topGermE (A.eval x) = d.topGerm (A.eval x))
    (elliptic : central → ∀ r ∈ ell, (fun x => regularCoord bt d.expansionE.1 x r) =ᶠ[F]
      fun x => regularCoord bt d.expansion.1 x r)
    (parabolic : central → ∀ r ∉ ell, (bt r : Dist d.B) d.test = 0) :
    (d.toOrdinary b₀ bt b hh hcoeff central ell noncentral elliptic parabolic).singular =
      d.singular := by
  refine Module.Basis.ext
    (d.toOrdinary b₀ bt b hh hcoeff central ell noncentral elliptic parabolic).basis fun r => ?_
  refine ((d.toOrdinary b₀ bt b hh hcoeff central ell noncentral elliptic
    parabolic).singular_basis r).trans ?_
  have hr : ((d.toOrdinary b₀ bt b hh hcoeff central ell noncentral elliptic parabolic).basis r :
      Dist A) = b₀ r.1 :=
    congrArg Subtype.val (Module.Basis.reindex_apply (b := b₀)
      (e := (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := ρ))).symm) (i' := r))
  rw [WeightedGermData.singular_apply, hr]
  rfl

end Ordinary

section Central

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  {D : HeightChart M B} {ι : Type w} {Z : Subgroup M} {ζ : Z →* Circle}
  {Y : Type s} [TopologicalSpace Y]

/-- Arthur, *A stable trace formula III*, Proposition 3.1(a) and (3.8) at a place, with a central
character, from the distribution-valued germ expansions. If at every class and every test the
regular difference `Φ f` carries weighted germ data, there is a unique linear map `ε` into the
equivariant almost compact orbital classes whose values are `Φ f` at every class. Moreover
`ε f + κ f` has compact support modulo `Z`, and at every class the central component of `ε f`
takes on the local dual the values of the difference of the endoscopic and the ordinary weighted
integrals at the test. Unlike `centralEpsilon_of_ordinaryGerms`, this does not use the scalar
cancellation statement: the cancellation is proved from the comparisons in the data. -/
theorem centralEpsilon_of_weightedGerms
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
    (data : ∀ f c, WeightedGermData.{u,w,l,e} (hg c) fun j : S => Φ f j.val)
    (bounded : ∀ f, ∃ K : Set Y, IsCompact K ∧
      ∀ j : S, Φ f j.val + (centralTests O Z ζ).eval j.val (κ f) ≠ 0 → p j ∈ K) :
    (∃! ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, ∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) ∧
    ∀ ε : H →ₗ[ℂ] (centralTests O Z ζ).Q, (∀ f i, (centralTests O Z ζ).eval i (ε f) = Φ f i) →
      (∀ f, ε f + κ f ∈ LinearMap.range (centralCompactToCentral O hZ hS)) ∧
      ∀ f c (τ : geometricAt (centralCompactTests O Z ζ S) (classFilter p c)),
        τ.1 (centralComponent O S (hY c) (ε f)) =
          (data f c).IE τ (data f c).test - (data f c).I τ (data f c).test := by
  obtain ⟨h₁, h₂⟩ := centralEpsilon_construction O hZ hS P hloc hht hfin g hg Φ hΦ κ
    (fun c f => (data f c).singular) (fun f c => (data f c).eventuallyEq) bounded
  refine ⟨h₁, fun ε hε => ⟨(h₂ ε hε).1, fun f c τ => ?_⟩⟩
  rw [(h₂ ε hε).2 f c τ, WeightedGermData.singular_apply]

end Central

end Langlands.Stabilization.Geometric
