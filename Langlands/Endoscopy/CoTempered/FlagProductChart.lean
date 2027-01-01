import Langlands.Endoscopy.CoTempered.FlagRegularPairs
import Langlands.Endoscopy.GenericIntertwining.UnramifiedProductCriterion
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport

/-! # Products in mixed coordinates at a conjugate parabolic -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Aubert.General Plancherel Plancherel.StandardIntertwining MeasureTheory
open FlagLiftProducts

universe g r t
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {S : Set (LeviParabolic M)} {d : LeviParabolic M → LeviParabolic M → ℕ}
  {b : ℕ+} {k : ℕ}

/-- The additive product formula and identity on the diagonal hold simultaneously
on a dense open set of parameters. -/
def DenseProducts {E : Type*} [TopologicalSpace E] (S : Set (LeviParabolic M))
    (d : LeviParabolic M → LeviParabolic M → ℕ)
    (σ : E → Representation ℂ M V) (I : ∀ z, SameLeviFamily M (σ z)) : Prop :=
  ∃ U : Set E, IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
    (I z).AdditiveOn S d ∧ ∀ P ∈ S, ∀ f, I z P P f = f

namespace DenseProducts

local notation "Λ" => Parameters b k
local notation "Ξ" => Fin (b.val + k) → ℂ

private def chart (b : ℕ+) (k : ℕ) : (Fin (b.val + k) → ℂ) ≃ₜ Parameters b k where
  toEquiv := finiteCoordinates b k
  continuous_toFun := continuous_pi fun i => continuous_apply (finSumFinEquiv i)
  continuous_invFun := continuous_pi fun i => continuous_apply (finSumFinEquiv.symm i)

variable {σ : Parameters b k → Representation ℂ M V} {I : ∀ z, SameLeviFamily M (σ z)}

private theorem pullMeromorphic (h : SameLeviFamily.MeromorphicOn K S σ I) :
    SameLeviFamily.MeromorphicOn K S (fun z => σ (chart b k z)) (fun z => I (chart b k z)) := by
  let e := chart b k
  have analytic (a : Λ → ℂ) (ha : AnalyticOnNhd ℂ a Set.univ) :
      AnalyticOnNhd ℂ (a ∘ e) Set.univ := fun z hz =>
    AnalyticAt.comp (ha (e z) (Set.mem_univ _)) (finiteCoordinates_analytic z hz)
  intro P hp Q hq
  obtain ⟨a,ha,⟨x,hx⟩,mer⟩ := h P hp Q hq
  obtain ⟨z,rfl⟩ := e.surjective x
  refine ⟨a ∘ e,analytic a ha,⟨z,hx⟩,?_⟩
  intro f hf
  obtain ⟨F,rfl⟩ := (Equiv.piCongrLeft (fun x => P.toParabolic.sections (σ x)) e.toEquiv).symm.surjective f
  have flat : P.Flat K σ F := by
    intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact hf u v
  obtain ⟨n,c,w,hc,hw,eq⟩ := mer F flat
  exact ⟨n,fun i => c i ∘ e,fun i z => w i (e z),fun i => analytic _ (hc i),
    fun i x y => hw i (e x) (e y),fun x => eq (e x)⟩

attribute [local instance] pairMeasurable pairBorel
variable {ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1)}

private theorem pullIntegrals (h : SameLeviFamily.RealizesOn S σ ν I) :
    SameLeviFamily.RealizesOn S (fun z => σ (chart b k z)) ν (fun z => I (chart b k z)) := by
  intro P hp Q hq
  obtain ⟨U,ho,⟨x,hx⟩,r⟩ := h P hp Q hq
  obtain ⟨z,rfl⟩ := (chart b k).surjective x
  exact ⟨chart b k ⁻¹' U,ho.preimage (chart b k).continuous,⟨z,hx⟩,fun y => r (chart b k y)⟩

private theorem of_chart
    (h : DenseProducts S d (fun z => σ (chart b k z)) (fun z => I (chart b k z))) :
    DenseProducts S d σ I := by
  obtain ⟨U,ho,hd,eq⟩ := h
  refine ⟨chart b k '' U,(chart b k).isOpenMap _ ho,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := (chart b k).surjective x
    exact image_closure_subset_closure_image (chart b k).continuous ⟨z,hd z,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact eq z hz

variable {ι : Type t} {std : ι → Parabolic G}

private def extend (std : ι → Parabolic G) (P : LeviParabolic M) : Option ι → Parabolic G :=
  fun i => i.elim P.toParabolic std

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem chambers {P : LeviParabolic M} (hp : P ∈ parabolicsWithLevi std M) :
    parabolicsWithLevi (extend std P) M = parabolicsWithLevi std M := by
  obtain ⟨i,g,hm,hp,hn⟩ := hp
  ext Q
  constructor
  · rintro ⟨(_|j),a,ha,hb,hc⟩
    · exact ⟨i,a*g,by rw [conjugateSubgroup_mul',hm]; exact ha,
        by rw [conjugateSubgroup_mul',hp]; exact hb,by rw [conjugateSubgroup_mul',hn]; exact hc⟩
    · exact ⟨j,a,ha,hb,hc⟩
  · rintro ⟨j,a,ha,hb,hc⟩
    exact ⟨some j,a,ha,hb,hc⟩

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem distance {P : LeviParabolic M} (hp : P ∈ parabolicsWithLevi std M) :
    chamberDistance (extend std P) M = chamberDistance std M := by
  obtain ⟨i,g,hm,_⟩ := hp
  have eq : levisContaining (extend std P) M = levisContaining std M := by
    ext L
    constructor
    · rintro ⟨hL,(_|j),a,ha⟩
      · exact ⟨hL,i,a*g,by rw [conjugateSubgroup_mul',hm]; exact ha⟩
      · exact ⟨hL,j,a,ha⟩
    · rintro ⟨hL,j,a,ha⟩
      exact ⟨hL,some j,a,ha⟩
  funext Q W
  unfold chamberDistance IsRootLevi
  rw [eq]

private theorem atDistinguished (criterion : UnramifiedProductCriterionStatement.{g,r,t})
    {P : LeviParabolic M} (hp : P ∈ parabolicsWithLevi std M)
    (proj : IsClosed (P.P : Set G) ∧ Continuous P.split.projection)
    (geom : ∀ j, IsClosed ((std j).P : Set G) ∧ Continuous (std j).split.projection)
    (fin : (parabolicsWithLevi std M).Finite)
    (π : Representation ℂ M V) (smooth : IsSmooth π) (closed : IsClosed (M : Set G))
    {n : ℕ} (D : M →* _root_.Multiplicative (Fin n → ℤ)) (q : ℝ) (cont : Continuous D)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (iw : ∀ Q ∈ parabolicsWithLevi std M, ∀ g : G, ∃ a ∈ Q.P, ∃ b ∈ K, g = a * b)
    (reg : ∀ Q ∈ parabolicsWithLevi std M, ∀ W ∈ parabolicsWithLevi std M,
      QuotientProperties Q W (ν Q W))
    (compat : LeviParabolic.MeasuresCompatibleOn (parabolicsWithLevi std M) (chamberDistance std M) ν)
    {τ : (Fin n → ℂ) → Representation ℂ M V} (ht : τ = unramifiedTwist π D q)
    {J : ∀ z, SameLeviFamily M (τ z)} (mer : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std M) τ J)
    (r : SameLeviFamily.RealizesOn (parabolicsWithLevi std M) τ ν J) :
    DenseProducts (parabolicsWithLevi std M) (chamberDistance std M) τ J := by
  subst τ
  have geom' : ∀ j, IsClosed (((extend std P) j).P : Set G) ∧
      Continuous ((extend std P) j).split.projection := by
    rintro (_|j)
    · exact proj
    · exact geom j
  have fin' := fin
  rw [← chambers hp] at fin' iw reg compat mer r ⊢
  rw [← distance hp] at compat ⊢
  exact criterion (extend std P) none π D q smooth closed cont geom' fin' K hc ho iw ν reg compat J mer r

/-- Apply the single-index product criterion to a mixed family whose original
parabolic belongs to the chamber set. -/
theorem of_criterion (criterion : UnramifiedProductCriterionStatement.{g,r,t})
    {P : LeviParabolic M} (hp : P ∈ parabolicsWithLevi std M)
    (proj : IsClosed (P.P : Set G) ∧ Continuous P.split.projection)
    (geom : ∀ j, IsClosed ((std j).P : Set G) ∧ Continuous (std j).split.projection)
    (fin : (parabolicsWithLevi std M).Finite)
    (π : Representation ℂ M V) (smooth : IsSmooth π) (closed : IsClosed (M : Set G))
    (D : Valuations M b k) (ht : σ = unramifiedTwist π D.H D.q)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (iw : ∀ Q ∈ parabolicsWithLevi std M, ∀ g : G, ∃ a ∈ Q.P, ∃ b ∈ K, g = a * b)
    (reg : ∀ Q ∈ parabolicsWithLevi std M, ∀ W ∈ parabolicsWithLevi std M,
      QuotientProperties Q W (ν Q W))
    (compat : LeviParabolic.MeasuresCompatibleOn (parabolicsWithLevi std M) (chamberDistance std M) ν)
    (mer : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi std M) σ I)
    (r : SameLeviFamily.RealizesOn (parabolicsWithLevi std M) σ ν I) :
    DenseProducts (parabolicsWithLevi std M) (chamberDistance std M) σ I := by
  let := closed.locallyCompactSpace
  have cont : Continuous D.finiteOrders := by
    apply Weil.continuous_of_open_kernel
    exact Subgroup.isOpen_mono (show commonNormKernel D.ν ≤ D.finiteOrders.ker from
      fun x hx => D.finiteOrders_one (D.trivial x hx))
      (commonNormKernelTopology M _ D.ν D.continuous).1
  subst σ
  apply of_chart
  exact atDistinguished criterion hp proj geom fin π smooth closed D.finiteOrders D.q cont hc ho
    iw reg compat (D.finiteTwist π) (pullMeromorphic mer) (pullIntegrals r)

end DenseProducts
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
