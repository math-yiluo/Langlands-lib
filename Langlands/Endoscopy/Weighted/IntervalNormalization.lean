import Langlands.Endoscopy.Weighted.UnitHeightOrbit

/-! # Normalization by the sum of ordinary unit integrals -/

noncomputable section
open Classical Module Filter Topology MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted.LeviRootRow
open GMFamily GMFamily.RootRestriction BasisRestriction Unramified
open scoped RealInnerProductSpace

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m w v y z
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {T : LeviRootRow A H}
  {Ω I : Type} [Fintype Ω] [Fintype I] {S : Finset (I → ℤ)} {x : Ω → E} {χ : Ω → I → ℤ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} {B : TwistedSpace G X} {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B}
  {M : OrbitMeasure dg Z}

namespace HeightOrbit
variable (O : T.HeightOrbit L F I U M)

/-- An ordinary integral computed with any compatible intermediate heights,
on the same quotient and with the same automorphism for the discriminant. -/
def OrdinaryAt (W : Submodule ℝ E) (a : Torus F I) (j : ℂ) : Prop :=
  ∃ Y : G → Finset E → W, (∀ g, IsPositiveOrthogonalSet T.R W (-Y g) ∧
      HeightsUnder T.R T.R W (A.flat L) (Y g) (O.height g)) ∧
    ∃ hv : ∀ z : Z, ∀ g, twistedWeight T.R W (Y (z.val * g)) = twistedWeight T.R W (Y g),
      j = twistedUnitIntegral B F (O.σ a) U (O.p a) Z (O.hp a) M.ν O.ω O.hω T.R W Y hv

variable (r : T.RootList L S x χ) (c : Ω → ℝ)
  (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j)

private theorem ordinary_eq {a : Torus F I} {j : ℂ} (R : leviSpaces T.R (A.flat L))
    (h : O.OrdinaryAt R.val a j) : j = (O.deformation r c).value R a := by
  obtain ⟨Y, hp, hv, rfl⟩ := h
  have hw : (fun g => twistedWeight T.R R.val (Y g)) =
      (fun g => twistedWeight T.R R.val (O.projected R g)) := by
    funext g
    exact projectedInvariance E _ _ T.root O.start R _ _ _ _ (O.positive g) (O.positive g)
      (O.projects R g).1 (hp g).1 (O.projects R g).2 (hp g).2 ⟨0, fun _ _ => (zero_add _).symm⟩
  change twistedUnitIntegral B F (O.σ a) U (O.p a) Z (O.hp a) M.ν O.ω O.hω T.R R.val Y hv =
    twistedUnitIntegral B F (O.σ a) U (O.p a) Z (O.hp a) M.ν O.ω O.hω T.R R.val
      (O.projected R) (O.invariant R)
  unfold twistedUnitIntegral
  simp only [hw]

theorem generic_eq {J : ↥(segment L H) → Torus F I → ℂ}
    (hj : ∀ R, ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a (J R a))
    (R : segment L H) : GenericEq S (J R) ((O.deformation r c).value ((O.embedding r c joins).equiv R)) := by
  have he : ((O.embedding r c joins).equiv R).val = A.flat R.val := by
    change mapSub (φ := (LinearIsometry.id : E →ₗᵢ[ℝ] E)) (A.flat R.val) = _
    ext z
    exact mem_mapSub_iff (φ := LinearIsometry.id) (V := A.flat R.val) (x := z)
  refine (eventually_nhdsWithin_iff (s := positions F S) (p := fun a =>
    J R a = (O.deformation r c).value ((O.embedding r c joins).equiv R) a)).mp ?_
  filter_upwards [hj R] with a ha
  apply O.ordinary_eq r c
  rw [he]
  exact ha

end HeightOrbit

/-- The weighted sum in the common coordinates of a Levi interval. -/
def intervalSum (A : LeviSpaces ι E) (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ)
    (J : ↥(segment L H) → Torus F I → ℂ) (a : Torus F I) : ℂ :=
  ∑ R : segment L H, onFlat (A.relative R.val ⊓ (A.relative L)ᗮ) x (weight χ c a) * J R a

namespace RootList
variable (r : T.RootList L S x χ) (c : Ω → ℝ) (J : ↥(segment L H) → Torus F I → ℂ)

/-- Realization of the shifted ordinary values, without an unshifted input. -/
def OnOrbit : Prop :=
  ∃ (G : Type t) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
    (_ : SecondCountableTopology G) (X : Type v) (_ : TopologicalSpace X) (_ : T2Space X)
    (B : TwistedSpace G X) (U : TwistedUnit B) (Z : Subgroup G) (dg : Measure G)
    (_ : dg.IsHaarMeasure) (M : OrbitMeasure dg Z) (O : T.HeightOrbit L F I U M),
    (O.deformation r c).HasCharts.{t,m,w,v,y,z} ∧
    ∀ R, ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a (J R a)

variable [CharZero F] {r c J} (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j)
  (hS : SeparatesConstants F S)

include joins hS in
/-- Convergence to the scalar in the moving integral graph and identification
of this scalar with the limit of the original finite sum. -/
theorem OnOrbit.normalization (h : r.OnOrbit.{t,m,w,v,y,z} c J) :
    Tendsto (intervalSum A x χ c J) (𝓝[positions F S] 1)
      (𝓝 (limUnder (𝓝[positions F S] 1) (intervalSum A x χ c J))) ∧
    T.MovingValues.{t,m,w,v,y,z,w} L S x χ c J
      (limUnder (𝓝[positions F S] 1) (intervalSum A x χ c J)) := by
  obtain ⟨G, _, _, _, _, _, _, _, _, X, _, _, B, U, Z, dg, _, M, O, hc, hj⟩ := h
  let u := limUnder (𝓝[positions F S] 1) ((O.orbit r c).integral M.ν)
  have hm : T.MovingValues.{t,m,w,v,y,z,w} L S x χ c J u :=
    O.movingValues r c joins hc rfl (O.generic_eq r c joins hj)
  let k := fun (R : segment L H) (a : Torus F I) =>
    onFlat (A.relative R.val ⊓ (A.relative L)ᗮ) x (weight χ c a)
  have hp : (J, u) ∈ unitIntegralPairs.{t,m,w,v,y,z} S k :=
    hm.pair (Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
  have ht : Tendsto (intervalSum A x χ c J) (𝓝[positions F S] 1) (𝓝 u) :=
    tendsto_unitIntegralPairs hS (Submodule.subset_span hp)
  have := nhdsWithin_positions_neBot hS (1 : Torus F I)
  rw [ht.limUnder_eq]
  exact ⟨ht, hm⟩

end RootList
end Langlands.Endoscopy.Weighted.LeviRootRow
