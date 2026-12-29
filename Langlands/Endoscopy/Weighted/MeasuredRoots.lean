import Langlands.Endoscopy.Weighted.MeasuredIntervals
import Langlands.Endoscopy.Weighted.BasisRestrictionProof

/-! # Grouping the roots of a measured interval -/

noncomputable section
open Classical Filter Topology MeasureTheory Module
open Langlands.Endoscopy.SimultaneousTransfer
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm LeviRootRow BasisRestriction Unramified
universe t v w s m y z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {x : Ω → E} {χ : Ω → I → ℤ} {c : Ω → ℝ}
  {x' : Ω' → E} {χ' : Ω' → I → ℤ} {c' : Ω' → ℝ}

namespace BasisRestriction

/-- Repeated directions may be grouped with their scales added. The scale
and character of a zero direction do not affect any coefficient. -/
structure RootGrouping (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ)
    (x' : Ω' → E) (χ' : Ω' → I → ℤ) (c' : Ω' → ℝ) where
  index : Ω → Ω'
  vector : ∀ i, x i = x' (index i)
  character : ∀ i, x' (index i) ≠ 0 → χ i = χ' (index i)
  scale : ∀ j, x' j ≠ 0 → c' j = ∑ i with index i = j, c i

def RootGrouping.refl (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ) : RootGrouping x χ c x χ c :=
  ⟨id, fun _ => rfl, fun _ _ => rfl, by intro j _; simp [Finset.sum_filter]⟩

theorem RootGrouping.coefficient (g : RootGrouping x χ c x' χ' c')
    (U : Submodule ℝ E) (a : Torus F I) :
    onFlat U x (weight χ c a) = onFlat U x' (weight χ' c' a) := by
  have he : x = x' ∘ g.index := funext g.vector
  rw [onFlat, he, groupMoment E Ω Ω' g.index, onFlat]
  have term (j : Ω') (hj : x' j ≠ 0) :
      (∑ i with g.index i = j, if (x' ∘ g.index) i ∈ U then weight χ c a i else 0) =
        if x' j ∈ U then weight χ' c' a j else 0 := by
    by_cases h : x' j ∈ U
    · rw [ite_eq_left h, weight, g.scale j hj, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hq := (Finset.mem_filter.mp hi).2
      rw [Function.comp_apply, hq, ite_eq_left h, weight, g.character i (hq.symm ▸ hj), hq]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Function.comp_apply, (Finset.mem_filter.mp hi).2, ite_eq_right h]
  unfold moment
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hi : LinearIndependent ℝ (x' ∘ f)
  · exact congrArg ((gramVolume (x' ∘ f) : ℂ) * ·)
      (Finset.prod_congr rfl fun j _ => term (f j) (hi.ne_zero j))
  · have hz : gramVolume (x' ∘ f) = 0 := not_ne_iff.mp (mt (gramVolume_ne_zero_iff _).mp hi)
    simp [hz]

end BasisRestriction

variable {A : Tests.{t,v}} {Y : Type s} [TopologicalSpace Y] {q : A.Index → Y} {O : OrbitalSpace A q}
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [FiniteDimensional ℝ E]
  {V : LeviSpaces ι E} {L H : ι} {T : LeviRootRow V H}

section Projected
open GMFamily.RootRestriction
variable {G X : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {B : TwistedSpace G X} {U : TwistedUnit B}
  {dg : Measure G} [dg.IsHaarMeasure] {Z : Subgroup G} {M : OrbitMeasure dg Z}
  [TopologicalSpace X] [T2Space X] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

/-- The ordinary integrand uses just the projected heights. Its integrability
can be checked with another root list for the same height orbit. -/
theorem LeviRootRow.HeightOrbit.ordinary_test_with (P : T.HeightOrbit L F I U M)
    {r : T.RootList L S x χ} (r' : T.RootList L S x' χ') (c' : Ω' → ℝ)
    (joins : ∀ i j, V.flat (i ⊔ j) = V.flat i ⊓ V.flat j)
    (h : (P.deformation r c).HasCharts.{t,m,w,t,y,z}) (R : segment L H) :
    ∀ᶠ a in 𝓝[positions F S] 1, P.OrdinaryAt (V.flat R.val) a
      (P.intervalTest r' c' joins R a (U.test B)) := by
  let Q := (P.embedding r' c' joins).equiv R
  have he : Q.val = V.flat R.val := by
    change mapSub (φ := (LinearIsometry.id : E →ₗᵢ[ℝ] E)) (V.flat R.val) = _
    ext z
    exact mem_mapSub_iff (φ := LinearIsometry.id) (V := V.flat R.val) (x := z)
  filter_upwards [h.integrable] with a ha
  rw [← he]
  exact ⟨P.projected Q, P.projects Q, P.invariant Q,
    (P.deformation r' c').projectedTest_eq Q a (ha Q)⟩

end Projected

attribute [local instance] UnitVolume.haar MeasuredIntervals.finite

/-- A realization of an ordinary form by the measured sum on a single
Levi interval, in the Haar coordinate of the form itself. -/
structure MeasuredForm (O : OrbitalSpace A q) (R : Ordinary A)
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : Finset (I → ℤ)) (T : LeviRootRow V H) (L : ι) where
  [topX : TopologicalSpace R.X]
  [t2X : T2Space R.X]
  [t2 : T2Space R.G]
  [lc : LocallyCompactSpace R.G]
  [sc : SecondCountableTopology R.G]
  [general : NeBot (𝓝[positions F S] 1)]
  U : TwistedUnit R.space
  data : MeasuredIntervals O U R.measure.μ F S T L
  form : R = data.ordinary

namespace MeasuredForm
variable {R : Ordinary A} (D : MeasuredForm O R F S T L)

/-- Generic ordinary values on this orbit, using the root list required
by the comparison with induction. -/
def Presents (k : O.RelevantOrbit) (r : T.RootList L S x χ) (c : Ω → ℝ)
    (J : ↥(segment L H) → Torus F I → ℂ) : Prop :=
  letI := D.topX
  letI := D.t2X
  letI := D.t2
  letI := D.lc
  letI := D.sc
  Nonempty (RootGrouping (D.data.x k) (D.data.χ k) (D.data.c k) x χ c) ∧
  ((D.data.orbit k).deformation r c).HasCharts.{t,m,w,t,y,z} ∧
  ∀ P, ∀ᶠ a in 𝓝[positions F S] 1, (D.data.orbit k).OrdinaryAt (V.flat P.val) a (J P a)

set_option maxHeartbeats 800000 in
variable {D} in
theorem Presents.normalized [CharZero F] {k : O.RelevantOrbit} {r : T.RootList L S x χ}
    {J : ↥(segment L H) → Torus F I → ℂ} (h : D.Presents.{t,v,w,s,m,y,z} k r c J)
    (hs : SeparatesConstants F S) :
    r.Normalized.{w,t,m,t,y,z} c J (R.r (D.data.measures.basicValue k)) := by
  let _ := D.topX
  let _ := D.t2X
  let _ := D.t2
  let _ := D.lc
  let _ := D.sc
  let _ := D.general
  obtain ⟨⟨g⟩, hc, hj⟩ := h
  have he : r.CommonOrbit.{w,t,m,t,y,z} c J
      (fun P a => D.data.test k P a (D.U.test R.space)) :=
    ⟨R.G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, R.X, inferInstance, inferInstance, R.space,
      D.U, D.data.Z k, R.measure.μ, R.measure.haar, D.data.M k, D.data.orbit k, hc, hj,
      (D.data.orbit k).ordinary_test_with (D.data.roots k) (D.data.c k) D.data.joins hc⟩
  obtain ⟨ho, hh⟩ := he.compare D.data.joins
  have hform : R.r = D.data.ordinary.r := congrArg Ordinary.r D.form
  rw [hform, D.data.ordinary_r]
  apply D.data.measures.normalized_of_shifted D.data.joins hs ho
  rw [D.data.measures.interpolate_apply, D.data.unitSums_eq]
  filter_upwards [hh] with a ha
  refine Finset.sum_congr rfl fun P _ => ?_
  exact congrArg₂ (· * ·) (g.coefficient _ a) (ha P).symm

end MeasuredForm

variable {G X : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {B : TwistedSpace G X} {U : TwistedUnit B}
  {dg : Measure G} [dg.IsHaarMeasure] [TopologicalSpace X] [T2Space X]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [NeBot (𝓝[positions F S] 1)]
  (D : MeasuredIntervals O U dg F S T L)

/-- The form constructed from the measured interval has this realization. -/
def MeasuredIntervals.realization : MeasuredForm O D.ordinary F S T L :=
  MeasuredForm.mk (topX := (inferInstance : TopologicalSpace X)) (t2X := (inferInstance : T2Space X))
    (t2 := (inferInstance : T2Space G)) (lc := (inferInstance : LocallyCompactSpace G))
    (sc := (inferInstance : SecondCountableTopology G)) U D rfl

theorem MeasuredIntervals.presents (h : D.Charts.{t,v,w,s,m,y,z}) (k : O.RelevantOrbit) :
    D.realization.Presents.{t,v,w,s,m,y,z} k (D.roots k) (D.c k)
      (fun P a => D.test k P a (U.test B)) :=
  ⟨⟨RootGrouping.refl _ _ _⟩, h k,
    (D.orbit k).ordinary_test (D.roots k) (D.c k) D.joins (h k)⟩

end Langlands.Endoscopy.Weighted
