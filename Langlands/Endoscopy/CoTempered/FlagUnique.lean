import Langlands.Endoscopy.CoTempered.FlagGlue
import Langlands.Endoscopy.CoTempered.MixedValuations
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison

/-! # Uniqueness of unnormalized mixed entries on disjoint initial domains -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Plancherel.StandardIntertwining MeasureTheory Filter _root_.Topology

universe g r
set_option maxHeartbeats 1500000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k
local notation "Ξ" => Fin (b.val + k) → ℂ

/-- Read a single vector of parameters in the two blocks of the mixed series. -/
def finiteCoordinates (b : ℕ+) (k : ℕ) : (Fin (b.val + k) → ℂ) ≃ Parameters b k :=
  Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ℂ)

theorem finiteCoordinates_analytic :
    AnalyticOnNhd ℂ (finiteCoordinates b k) Set.univ := by
  intro z _
  apply analyticAt_pi_iff.mpr
  intro i
  exact (ContinuousLinearMap.proj (finSumFinEquiv i) : (Ξ) →L[ℂ] ℂ).analyticAt z

namespace Valuations
variable {M : Type g} [Group M] [TopologicalSpace M] (D : Valuations M b k)

def finiteOrders : M →* _root_.Multiplicative (Fin (b.val + k) → ℤ) where
  toFun x := _root_.Multiplicative.ofAdd (fun i => (D.H x).toAdd (finSumFinEquiv.symm i))
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

theorem finiteOrders_one {x : M} (h : D.H x = 1) : D.finiteOrders x = 1 := by
  simp [finiteOrders,h]
  rfl

theorem finiteTwist {V : Type r} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) :
    (fun z => unramifiedTwist π D.H D.q (finiteCoordinates b k z)) =
      unramifiedTwist π D.finiteOrders D.q := by
  funext z
  unfold unramifiedTwist
  apply congrArg (fun χ => Langlands.twist χ π)
  apply MonoidHom.ext
  intro x
  apply Units.ext
  have s : ∑ i, finiteCoordinates b k z i * ((D.H x).toAdd i : ℂ) =
      ∑ i, z i * ((D.finiteOrders x).toAdd i : ℂ) := by
    refine Fintype.sum_equiv finSumFinEquiv _ _ ?_
    intro i
    change z (finSumFinEquiv i) * _ = z _ * ((D.H x).toAdd (finSumFinEquiv.symm (finSumFinEquiv i)) : ℂ)
    rw [Equiv.symm_apply_apply]
  exact congrArg (fun a : ℂ => Complex.exp (-a * (Real.log D.q : ℂ))) s

end Valuations

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {π : Parameters b k → Representation ℂ M V} {P Q : LeviParabolic M}
  {I J : ∀ p, (P.toParabolic.ind (π p)).IntertwiningMap (Q.toParabolic.ind (π p))}

namespace MeromorphicPair

private def Expansion {n : ℕ} (K : Subgroup G) (P Q : LeviParabolic M)
    (σ : (Fin n → ℂ) → Representation ℂ M V)
    (T : ∀ p, (P.toParabolic.ind (σ p)).IntertwiningMap (Q.toParabolic.ind (σ p)))
    (d : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ f : ∀ p, P.toParabolic.sections (σ p), P.Flat K σ f →
    ∃ (m : ℕ) (a : Fin m → (Fin n → ℂ) → ℂ) (v : Fin m → ∀ p, Q.toParabolic.sections (σ p)),
      (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, Q.Flat K σ (v i)) ∧
      ∀ p, d p ≠ 0 → d p • T p (f p) = ∑ i, a i p • v i p

private theorem liftFamily {X Y : Type*} (e : X ≃ Y) (A : Y → Type*)
    (f : ∀ x, A (e x)) : ∃ F : ∀ y, A y, (fun x => F (e x)) = f :=
  (Equiv.piCongrLeft A e).symm.surjective f

private theorem onRange {X Y : Type*} (e : X ≃ Y) (A : Y → Prop)
    (h : ∀ x, A (e x)) : ∀ y, A y :=
  fun y => e.apply_symm_apply y ▸ h (e.symm y)

private theorem onPairs {X Y : Type*} (e : X ≃ Y) (A : Y → Y → Prop)
    (h : ∀ x x', A (e x) (e x')) : ∀ y y', A y y' :=
  onRange e (fun y => ∀ y', A y y') (fun x => onRange e (A (e x)) (h x))

private theorem pullAnalytic {n : ℕ} (e : (Fin n → ℂ) ≃ Λ)
    (he : AnalyticOnNhd ℂ e Set.univ) (a : Λ → ℂ)
    (ha : AnalyticOnNhd ℂ a Set.univ) : AnalyticOnNhd ℂ (a ∘ e) Set.univ := by
  intro z hz
  exact AnalyticAt.comp (ha (e z) (Set.mem_univ _)) (he z hz)

private theorem finiteExpansion {n : ℕ} (e : (Fin n → ℂ) ≃ Λ)
    (he : AnalyticOnNhd ℂ e Set.univ) (hI : MeromorphicPair K P Q π I) :
    ∃ d : Λ → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
      Expansion K P Q (fun z => π (e z)) (fun z => I (e z)) (d ∘ e) := by
  obtain ⟨d,hd,nd,h⟩ := hI
  refine ⟨d,hd,nd,?_⟩
  intro f hf
  obtain ⟨F,rfl⟩ := liftFamily e (fun p => P.toParabolic.sections (π p)) f
  have flat : P.Flat K π F := onPairs e (fun x y => ∀ g ∈ K,
    P.toParabolic.eval (π x) (F x) g = P.toParabolic.eval (π y) (F y) g) hf
  obtain ⟨m,a,v,ha,hv,eq⟩ := h F flat
  exact ⟨m,fun i => a i ∘ e,fun i z => v i (e z),
    fun i => pullAnalytic e he (a i) (ha i),fun i z w => hv i (e z) (e w),fun z => eq (e z)⟩

variable [MeasurableSpace (WeylQuotient P.N Q.N 1)] [OpensMeasurableSpace (WeylQuotient P.N Q.N 1)]
  {μ : Measure (WeylQuotient P.N Q.N 1)}

private theorem compareFinite {n : ℕ} (D : M →* _root_.Multiplicative (Fin n → ℤ)) (q : ℝ)
    (ρ : Representation ℂ M V) (smooth : IsSmooth ρ)
    (closed : IsClosed (M : Set G)) (ho : IsOpen (K : Set G))
    (iw : ∀ g : G, ∃ a ∈ P.P, ∃ t ∈ K, g = a * t)
    (iw' : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t)
    (triv : ∀ a : P.P, (a : G) ∈ K → D (P.split.projection a) = 1)
    {σ : (Fin n → ℂ) → Representation ℂ M V} (e : σ = unramifiedTwist ρ D q)
    {T T' : ∀ p, (P.toParabolic.ind (σ p)).IntertwiningMap (Q.toParabolic.ind (σ p))}
    {d d' : (Fin n → ℂ) → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (nd : ∃ p, d p ≠ 0)
    (hd' : AnalyticOnNhd ℂ d' Set.univ) (nd' : ∃ p, d' p ≠ 0)
    (h : Expansion K P Q σ T d) (h' : Expansion K P Q σ T' d')
    {U U' : Set (Fin n → ℂ)} (o : IsOpen U) (u : U.Nonempty) (o' : IsOpen U') (u' : U'.Nonempty)
    (r : ∀ p ∈ U, P.Realizes Q (σ p) μ (T p)) (r' : ∀ p ∈ U', P.Realizes Q (σ p) μ (T' p)) :
    ∀ p, d p ≠ 0 → d' p ≠ 0 → T p = T' p := by
  subst σ
  exact LeviParabolic.eq_of_realizes_of_meromorphic (J₁ := T) (J₂ := T') ho iw triv iw'
    smooth (compactCofinal closed) μ hd nd hd' nd' h h' o u o' u' r r'

private theorem preimage_nonempty {n : ℕ} (e : (Fin n → ℂ) ≃ Λ) {U : Set Λ} (h : U.Nonempty) :
    (e ⁻¹' U).Nonempty := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨z,rfl⟩ := e.surjective p
  exact ⟨z,hp⟩

private theorem compareReindexed {n : ℕ} (e : (Fin n → ℂ) ≃ Λ)
    (hae : AnalyticOnNhd ℂ e Set.univ) (D₀ : M →* _root_.Multiplicative (Fin n → ℤ)) (q : ℝ)
    (ρ : Representation ℂ M V) (he : (fun z => π (e z)) = unramifiedTwist ρ D₀ q)
    (smooth : IsSmooth ρ)
    (closed : IsClosed (M : Set G)) (ho : IsOpen (K : Set G))
    (iw : ∀ g : G, ∃ a ∈ P.P, ∃ t ∈ K, g = a * t)
    (iw' : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t)
    (triv : ∀ a : P.P, (a : G) ∈ K → D₀ (P.split.projection a) = 1)
    (hI : MeromorphicPair K P Q π I) (hJ : MeromorphicPair K P Q π J)
    {U U' : Set Λ} (o : IsOpen U) (u : U.Nonempty) (o' : IsOpen U') (u' : U'.Nonempty)
    (r : ∀ p ∈ U, P.Realizes Q (π p) μ (I p)) (r' : ∀ p ∈ U', P.Realizes Q (π p) μ (J p)) :
    OffZeros (fun p => I p = J p) := by
  obtain ⟨d,hd,nd,h⟩ := finiteExpansion (π := π) (I := I) (P := P) (Q := Q) e hae hI
  obtain ⟨d',hd',nd',h'⟩ := finiteExpansion (π := π) (I := J) (P := P) (Q := Q) e hae hJ
  have nz {a : Λ → ℂ} (ha : ∃ p, a p ≠ 0) : ∃ z, (a ∘ e) z ≠ 0 := by
    obtain ⟨p,hp⟩ := ha
    obtain ⟨z,rfl⟩ := e.surjective p
    exact ⟨z,hp⟩
  have hc : Continuous e := continuous_iff_continuousAt.mpr
    (fun z => (hae z (Set.mem_univ _)).continuousAt)
  have h₁ : OffZeros (fun p => d p ≠ 0) := ⟨d,hd,nd,fun _ => id⟩
  have h₂ : OffZeros (fun p => d' p ≠ 0) := ⟨d',hd',nd',fun _ => id⟩
  refine (h₁.and h₂).imp (onRange e (fun p => d p ≠ 0 ∧ d' p ≠ 0 → I p = J p) ?_)
  intro z hz
  exact compareFinite (P := P) (Q := Q) (K := K) (σ := fun z => π (e z)) D₀ q ρ smooth closed ho iw iw'
    triv he (T := fun z => I (e z)) (T' := fun z => J (e z)) (d := d ∘ e) (d' := d' ∘ e)
    (pullAnalytic e hae d hd) (nz nd) (pullAnalytic e hae d' hd') (nz nd') h h'
    (o.preimage hc) (preimage_nonempty e u)
    (o'.preimage hc) (preimage_nonempty e u') (μ := μ)
    (fun x hx => r (e x) hx) (fun x hx => r' (e x) hx) z hz.1 hz.2

/-- The two domains of realization can be disjoint in the mixed
unramified parameter space. -/
theorem agree_twists (D : Valuations M b k) (ρ : Representation ℂ M V)
    (eπ : π = unramifiedTwist ρ D.H D.q) (smooth : IsSmooth ρ)
    (closed : IsClosed (M : Set G)) (ho : IsOpen (K : Set G))
    (iw : ∀ g : G, ∃ a ∈ P.P, ∃ t ∈ K, g = a * t)
    (iw' : ∀ g : G, ∃ a ∈ Q.P, ∃ t ∈ K, g = a * t)
    (triv : ∀ a : P.P, (a : G) ∈ K → D.H (P.split.projection a) = 1)
    (hI : MeromorphicPair K P Q π I) (hJ : MeromorphicPair K P Q π J)
    {U U' : Set Λ} (o : IsOpen U) (u : U.Nonempty) (o' : IsOpen U') (u' : U'.Nonempty)
    (r : ∀ p ∈ U, P.Realizes Q (π p) μ (I p)) (r' : ∀ p ∈ U', P.Realizes Q (π p) μ (J p)) :
    OffZeros (fun p => I p = J p) := by
  have he : (fun z => π (finiteCoordinates b k z)) = unramifiedTwist ρ D.finiteOrders D.q :=
    (congrArg (fun f : Λ → Representation ℂ M V => fun z => f (finiteCoordinates b k z)) eπ).trans
      (D.finiteTwist ρ)
  exact compareReindexed (P := P) (Q := Q) (K := K) (π := π) (I := I) (J := J) (μ := μ)
    (finiteCoordinates b k) finiteCoordinates_analytic D.finiteOrders D.q ρ he
    smooth closed ho iw iw' (fun a ha => D.finiteOrders_one (triv a ha)) hI hJ o u o' u' r r'

end MeromorphicPair
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
