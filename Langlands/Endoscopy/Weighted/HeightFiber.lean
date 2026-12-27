import Langlands.Endoscopy.Weighted.UnitHeightOrbit
import Langlands.Endoscopy.Weighted.RelativeFiber
import Langlands.Endoscopy.Weighted.UnitSpecializationProof
import Langlands.Endoscopy.Weighted.RootRefinement

/-! # Centralizer roots in the modified orbital integral -/

noncomputable section
open Classical Module Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted.LeviRootRow
open GMFamily BasisRestriction ChamberWeight Langlands.Endoscopy.Weighted.Unramified
open scoped RealInnerProductSpace

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t w v y z l m n
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {T : LeviRootRow A H}
  {Ω I Δ : Type} [Fintype Ω] [Fintype I] [Fintype Δ] {S : Finset (I → ℤ)}
  {x : Ω → E} {χ : Ω → I → ℤ} {R : Finset E} {c : Ω → ℝ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Ordinary roots indexed by `Δ`, grouped by their character on the twisted
center. The vector identity is required only away from the zero direction. -/
structure RootList.FiberRoots (r : T.RootList L S x χ) (c : Ω → ℝ) (R : Finset E)
    (Δ : Type) [Fintype Δ] where
  p : Δ → Ω
  α : Δ → E
  slope : Δ → ℝ
  d : Δ → ℝ
  projects : ProjectsRoots T.R R (A.flat L) (r.α ∘ p) α slope
  vectors : ∀ i, x i ≠ 0 → c i • x i = rootSum p
    (fun j => d j • (restrictedRoot (A.flat L) (α j) : E)) i

namespace RootList.FiberRoots
variable {r : T.RootList L S x χ} (D : r.FiberRoots c R Δ)

omit [Fintype Ω] [Fintype I] in
theorem coefficient (i : Ω) (hi : x i ≠ 0) :
    c i = ∑ j with D.p j = i, D.slope j * D.d j := by
  apply smul_left_injective ℝ hi
  dsimp only
  rw [D.vectors i hi, rootSum, Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hp := (D.projects j).2.2.2
  simp only [Function.comp_apply, (Finset.mem_filter.mp hj).2] at hp
  rw [hp, Submodule.coe_smul, ← r.projects, smul_smul, mul_comm]

/-- Regroup the symmetric correction before taking the chamber weight. -/
theorem modified_eq (a : Torus F I) (Y : Finset E → A.flat L) :
    modified (A.flat L) Y r.α (parameters χ c a) =
      modified (A.flat L) Y (r.α ∘ D.p) (D.slope * parameters (χ ∘ D.p) D.d a) := by
  funext Q
  unfold modified
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ D.p]
  refine Finset.sum_congr rfl ?_
  intro i _
  let u := restrictedRoot (A.flat L) (if r.α i ∈ Q then r.α i else -r.α i)
  refine Eq.trans (b := ∑ j with D.p j = i,
      (D.slope j * parameters (χ ∘ D.p) D.d a j / 2) • u) ?_ ?_
  · by_cases hi : x i = 0
    · have h0 : restrictedRoot (A.flat L) (r.α i) = 0 := Subtype.ext ((r.projects i).symm.trans hi)
      have hu : u = 0 := by
        unfold u
        split
        · exact h0
        · rw [restrictedRoot, map_neg, ← restrictedRoot, h0, neg_zero]
      change (_ : ℝ) • u = _
      simp only [hu, smul_zero, Finset.sum_const_zero]
    rw [← Finset.sum_smul]
    congr 1
    rw [parameters, D.coefficient i hi, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [parameters, Function.comp_apply, (Finset.mem_filter.mp hj).2, mul_assoc]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [u, Pi.mul_apply, Function.comp_apply, (Finset.mem_filter.mp hj).2]

end RootList.FiberRoots

namespace HeightOrbit
variable [CharZero F] {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X] [T2Space X]
  {B : TwistedSpace G X} {Z H₀ : Subgroup G} {dg : Measure G} {U : TwistedUnit B}
  {M : OrbitMeasure dg Z} {C : Type t} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [MeasurableSpace C] [BorelSpace C] [T2Space C] [LocallyCompactSpace C] [SecondCountableTopology C]
  {Y : Type y} [TopologicalSpace Y] [T2Space Y] {J : Subgroup C} {j : C →* G} {a : Submodule ℝ E}
  {r : T.RootList L S x χ}

/-- Face data for the ordinary roots give the required parabolic expansion
of the translated quotient integrand at every representative. -/
theorem fiber (fiberLaw : RelativeFiberStatement.{t,w,v,y,t,z,l,m,n})
    (O : T.HeightOrbit L F I U M) (D : r.FiberRoots c R Δ)
    (V : TwistedSpace C Y) (K : RelativeHeights U j T.R R (A.flat L) a)
    (q : C ≃ₜ* H₀) (incl : Y → X) (ν : Measure (LeftQuotient J))
    (hq : ∀ x, (q x).val = j x) (hB : B.IsTopological) (hi : IsClosedEmbedding incl)
    (he : ∀ x y, incl (V.conj x y) = B.conj (j x) (incl y))
    (hK : O.height = K.K) (hJ : J ≤ K.M) (hu : ∀ x, ‖(O.ω x : ℂ)‖ = 1)
    (hs : SeparatesConstants F S) (hR : IsRootSet R) (ha : IsLeviSpace R a) (hle : A.flat L ≤ a)
    (align : ∀ α ∈ R, restrictedRoot (A.flat L) α ≠ 0 →
      ∃ β ∈ T.R, ∃ s : ℝ, restrictedRoot (A.flat L) α = s • restrictedRoot (A.flat L) β)
    (P : FaceSections T.R R (A.flat L) a)
    (pieces : ∀ Q ∈ faces T.R (A.flat L), ∀ W ∈ P.support Q,
      RelativeRaoFace.{t,w,v,y,t,z,l,m,n} S (O.orbit r c) K V incl ν Q (P.selected Q W)
        D.α (parameters (χ ∘ D.p) D.d)) (g : G) :
    ∃ f ∈ Submodule.span ℂ (parabolicTerms.{t,max t m,w,t,y,t,z} S J ν (O.orbit r c).δ),
      ∀ᶠ h in 𝓝[positions F S] 1, outerFiber q ((O.orbit r c).integrand h) g = f h := by
  refine fiberLaw S V K (O.orbit r c) q incl ν hq hB hi he rfl O.unramified hJ hu
    (dense_positions hs) T.root O.start hR ha hle align (hK ▸ O.positive)
    P Δ (r.α ∘ D.p) D.α D.slope D.projects (parameters (χ ∘ D.p) D.d) ?_ pieces g
  refine Eventually.of_forall fun h g _ => ?_
  change twistedWeight T.R (A.flat L) (modified (A.flat L) (O.height g) r.α (parameters χ c h)) = _
  rw [hK, D.modified_eq]

end HeightOrbit

end Langlands.Endoscopy.Weighted.LeviRootRow
