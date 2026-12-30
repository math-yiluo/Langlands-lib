import Langlands.Endoscopy.Real.ProductRealRotationTraceCoset

/-! # Separating the elliptic contribution to a coset density -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive _root_.InnerProductSpace
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  {Y : FullSigns hn φ C} (ρ : RowExtensions.{u,v,w} F μ Y z)

namespace RotationModel
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin

private theorem split_local (hR : R.IsInnerType) {S : Set R.zeroGroup} {b c : R.zeroGroup → ℂ}
    (he : b =ᵐ[μ.restrict S] c) : LocallyIntegrable b μ ↔
      LocallyIntegrable c (μ.restrict S) ∧ LocallyIntegrable b (μ.restrict Sᶜ) := by
  simp only [locallyIntegrable_iff_tests hR,← forall_and]
  refine forall_congr' fun f => ?_
  have he' : (fun g : R.zeroGroup => f.val g * b g) =ᵐ[μ.restrict S]
      fun g => f.val g * c g := he.mono fun g hg => congrArg (f.val g * ·) hg
  rw [← integrable_congr he']
  change Integrable _ μ ↔ IntegrableOn _ S μ ∧ IntegrableOn _ Sᶜ μ
  rw [← integrableOn_union,Set.union_compl_self,integrableOn_univ]

variable [NeZero m] {j : Chart d (alternating m)} {J : ComplexChart j} {L : Module.Dual ℂ (algebra m)}
  (hL : C.StableSource hn E J L)
  (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
  (V : NegativeCoset m d → PairSigns m → ℂ)
  (S : Set R.zeroGroup) (t : R.zeroGroup → PairSigns m) (p : R.zeroGroup → CompactElliptic m)

/-- On the indicated part of the norm-one slice, the coset points admit the given regular
chart data and the proposed values satisfy the factored comparison there. -/
def IsFactoredOn (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (μ : Measure R.zeroGroup)
    (C : Chamber s k) (J : ComplexChart j) (L : Module.Dual ℂ (algebra m))
    (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
    (V : NegativeCoset m d → PairSigns m → ℂ)
    (S : Set R.zeroGroup) (t : R.zeroGroup → PairSigns m) (p : R.zeroGroup → CompactElliptic m) : Prop :=
  ∀ᵐ g ∂μ.restrict S,
    (∃ (i : Chart d (t g)) (I : ComplexChart i), I.Realizes (M.negativeCoset E hm hm' g).val (p g)) ∧
    Function.Injective (eigenvalues (includeCircle m (p g))) ∧
    C.FactoredComparison hn E J L η (t g) (M.negativeCoset E hm hm' g).val (p g)
      (V (M.negativeCoset E hm hm' g))

variable {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))

include hL hs in
theorem recoverTrace_on (hr : M.IsFactoredOn E hm hm' μ C J L η V S t p) :
    let v := V ∘ M.negativeCoset E hm hm'
    let b (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B ho (v g)
    (∀ᵐ g ∂μ.restrict S, ∀ r, v g r = alternatingTransform e B ho (b g)
      (supportComponent B ho (toRotationDual m r))) ∧
    (∀ᵐ g ∂μ.restrict S, b g = twistedValue hn z (t g) (C.shiftedWeight hn) (p g)) := by
  intro v b
  rw [← Filter.eventually_and]
  filter_upwards [hr] with g hg
  obtain ⟨⟨i,I,hδ⟩,hu,hv⟩ := hg
  let c : F.OrientedClasses.{u,v,w} μ φ → ℂ := twistedValue hn z (t g) (C.shiftedWeight hn) (p g)
  have hb : C.shiftedWeight hn none = 0 := by rw [hL.shiftedWeight_eq]; rfl
  have he : v g = fun r => alternatingTransform e B ho c (supportComponent B ho (toRotationDual m r)) := by
    funext r
    obtain ⟨q⟩ := EllipticSum.exists_section realEllipticWeylSum r
    exact ((hL.factoredComparison_iff η hδ hu _).mp hv r q).trans
      (twistedComparison_twistedValue (e := e) B ho hs I hb hδ hu r q).symm
  have he' : b g = c := by
    change recoverTrace e B ho (v g) = c
    rw [he,recoverTrace_transform (e := e) B ho hs]
  exact ⟨by rw [he']; exact congrFun he,he'⟩

variable [μ.IsHaarMeasure]
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {a : Move s} (ha : OrientedSpectrum φ (C.exponent a))

include hP hind h hx hφ ha hL in
theorem existsUnique_cosetDensity_region_iff (hS : NullMeasurableSet S μ)
    (hr : M.IsFactoredOn E hm hm' μ C J L η V S t p) :
    let v := V ∘ M.negativeCoset E hm hm'
    let o := OrderedPresentation.nonempty h hx ha hn
    let b (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B o (v g)
    let c (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ :=
      twistedValue hn z (t g) (C.shiftedWeight hn) (p g)
    (∃! W : (X : F.OrientedClasses.{u,v,w} μ φ) → M.OrthogonalLift X.out.val, ∀ f r,
      TraceIntegral μ (fun g => f.val g * v g r)
        (M.orthogonalTraceTransform E hm hm' ρ W (-1) f r)) ↔
    (∀ᵐ g ∂μ.restrict Sᶜ, ∀ r, v g r = alternatingTransform e B o (b g)
      (supportComponent B o (toRotationDual m r))) ∧
    (∀ X, LocallyIntegrable (fun g => c g X) (μ.restrict S) ∧
      LocallyIntegrable (fun g => b g X) (μ.restrict Sᶜ)) ∧
    IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1))
      (fun X f => (∫ g : R.zeroGroup in S, f.val g * c g X ∂μ) +
        ∫ g : R.zeroGroup in Sᶜ, f.val g * b g X ∂μ) := by
  intro v o b c
  have hR := connectedRealPointsInnerType A G R hc
  have hsign := supportSigns_bijective.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E
  obtain ⟨hrec,he⟩ := M.recoverTrace_on E hm hm' hL η V S t p B o hsign hr
  have he' (X) : (fun g => b g X) =ᵐ[μ.restrict S] fun g => c g X :=
    he.mono fun g hg => congrFun hg X
  refine Iff.trans (M.existsUnique_cosetDensity_iff E hm hm' ρ B hP hind h hx hφ ha V) ?_
  refine and_congr ⟨fun h => ae_restrict_of_ae h,ae_of_ae_restrict_of_ae_restrict_compl S hrec⟩ ?_
  have hl := forall_congr' fun X => split_local hR (he' X)
  rw [← hl]
  refine and_congr_right fun hi => ?_
  apply iff_of_eq
  apply congrArg (IsTraceSlice (α := M.mirrorAction E) (M.mirrorAction_continuous E hm hm' (-1)))
  funext X f
  rw [← integral_add_compl₀ hS ((locallyIntegrable_iff_tests hR _).mp (hi X) f)]
  exact congrArg (· + _) (integral_congr_ae ((he' X).mono fun g hg => congrArg (f.val g * ·) hg))

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
