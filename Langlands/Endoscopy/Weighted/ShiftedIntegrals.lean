import Langlands.Endoscopy.Weighted.UnitLimit

/-! # Ordinary forms built from test-linear integrals on general positions -/

noncomputable section
open Filter Topology MeasureTheory Classical Module
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted
open GMFamily LogGerm OrbitalGerm Unramified LeviRootRow BasisRestriction
universe u v s w t m l₁ l₂ l₃
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {L H : ι} {T : LeviRootRow A H}
  {Ω I : Type} [Fintype Ω] [Fintype I] {S : Finset (I → ℤ)} {x : Ω → E} {χ : Ω → I → ℤ}
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : T.RootList L S x χ} {c : Ω → ℝ} {J K : ↥(segment L H) → Torus F I → ℂ}

namespace LeviRootRow.RootList

/-- The two computations may choose different projected orthogonal families
at a given shift. They share the measure, deformation and height family. -/
def CommonOrbit (r : T.RootList L S x χ) (c : Ω → ℝ)
    (J K : ↥(segment L H) → Torus F I → ℂ) : Prop :=
  ∃ (G : Type t) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : T2Space G) (_ : LocallyCompactSpace G)
    (_ : SecondCountableTopology G) (X : Type l₁) (_ : TopologicalSpace X) (_ : T2Space X)
    (B : TwistedSpace G X) (U : TwistedUnit B) (Z : Subgroup G) (dg : Measure G)
    (_ : dg.IsHaarMeasure) (M : OrbitMeasure dg Z) (O : T.HeightOrbit L F I U M),
    (O.deformation r c).HasCharts.{t,m,w,l₁,l₂,l₃} ∧
    (∀ R, ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a (J R a)) ∧
    (∀ R, ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a (K R a))

set_option maxHeartbeats 600000 in
theorem CommonOrbit.compare (h : r.CommonOrbit.{w,t,m,l₁,l₂,l₃} c J K)
    (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j) :
    r.OnOrbit.{t,m,w,l₁,l₂,l₃} c J ∧
    ∀ᶠ a in 𝓝[positions F S] 1, ∀ R, J R a = K R a := by
  obtain ⟨G, g, tG, tg, ms, bs, t2, lc, sc, X, tX, tX₂, B, U, Z, dg, hm, M, O, hc, hj, hk⟩ := h
  refine ⟨⟨G, g, tG, tg, ms, bs, t2, lc, sc, X, tX, tX₂, B, U, Z, dg, hm, M, O, hc, hj⟩,
    eventually_all.mpr fun R => ?_⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [O.generic_eq r c joins hj R, O.generic_eq r c joins hk R] with i hi hi' hpos
  exact (hi hpos).trans (hi' hpos).symm

end LeviRootRow.RootList

variable {B : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y}
  {O : OrbitalSpace B q} {G X : Type u} [MeasurableSpace G]

/-- The coefficients are attached to rational orbits. The integral at a
fixed shift is linear in both the ambient test and the input distribution. -/
structure ShiftedIntegrals (O : OrbitalSpace B q) (G X : Type u) [MeasurableSpace G]
    (F : Type t) [Field F] (I : Type) (L H : ι) where
  coefficient : O.RelevantOrbit → ↥(segment L H) → Torus F I → ℂ
  integral : ↥(segment L H) → Torus F I → Measure G → (X → ℂ) →ₗ[ℂ] Form B

namespace ShiftedIntegrals
variable (D : ShiftedIntegrals O G X F I L H) (M : O.PointMeasures)

def sums (ν : Measure G) : (X → ℂ) →ₗ[ℂ] O.RelevantOrbit → Torus F I → ℂ where
  toFun f k a := ∑ R, D.coefficient k R a * D.integral R a ν f (M.basicValue k)
  map_add' f g := by
    funext k a
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    funext k a
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, mul_smul_comm,
      Finset.smul_sum]

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

omit [OrderBot ι] [Fintype I] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
theorem sum_on_orbit (ν : Measure G) (f : X → ℂ) (k : O.RelevantOrbit) (z : ℂ) (a : Torus F I) :
    M.interpolate (D.sums M ν f) (z • M.basicValue k) a =
      ∑ R, D.coefficient k R a * D.integral R a ν f (z • M.basicValue k) := by
  rw [map_smul, M.interpolate_apply]
  simp only [sums, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.smul_sum, map_smul,
    mul_smul_comm]

variable {P : Ordinary B} (D' : ShiftedIntegrals O P.G P.X F I L H)

/-- Construct all values using the indicated filter at the identity. -/
def Builds (S : Finset (I → ℤ)) : Prop :=
  ∃ _ : NeBot (𝓝[positions F S] 1), ∀ ν,
    P.J ν = (M.limitForm (𝓝[positions F S] 1)).comp (D'.sums M ν)

omit [OrderBot ι] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem builds_limit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    (μ : UnitVolume G) (Z : TwistedSpace G X) (x₀ : X)
    (hx : μ.K.map (Z.ad x₀).toMonoidHom = μ.K)
    (S : Finset (I → ℤ)) [hn : NeBot (𝓝[positions F S] 1)] :
    Builds (P := M.limitOrdinary (𝓝[positions F S] 1) μ Z x₀ hx (D.sums M)) M D S :=
  ⟨hn, fun _ => rfl⟩

/-- Compare on a single orbital line, keeping the unshifted value out of
the two integral formulas. -/
def AtPoint (M : O.PointMeasures) (D : ShiftedIntegrals O P.G P.X F I L H)
    (r : T.RootList L S x χ) (c : Ω → ℝ) (J : ↥(segment L H) → Torus F I → ℂ)
    (η : Dist B) : Prop :=
  (∃ (k : O.RelevantOrbit) (z : ℂ), η = z • M.basicValue k ∧
    ∀ R a, D.coefficient k R a =
      onFlat (A.relative R.val ⊓ (A.relative L)ᗮ) x (weight χ c a)) ∧
  r.CommonOrbit.{w,t,m,l₁,l₂,l₃} c J
    (fun R a => D.integral R a P.measure.μ (P.coset.indicator fun _ => 1) η)

variable {M} {D' : ShiftedIntegrals O P.G P.X F I L H}

def orbitIndex (i : O.Relevant) : O.RelevantOrbit := ⟨_, i, rfl⟩

/-- The measure used to present a point can differ from the one used to
interpolate the shifted families. -/
theorem AtPoint.of_value (N : O.PointMeasures) (i : O.Relevant)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (hw : ∀ R a, D'.coefficient (orbitIndex i) R a =
      onFlat (A.relative R.val ⊓ (A.relative L)ᗮ) x (weight χ c a))
    (ho : r.CommonOrbit.{w,t,m,l₁,l₂,l₃} c J
      (fun R a => D'.integral R a P.measure.μ (P.coset.indicator fun _ => 1) (N.value i))) :
    AtPoint.{u,v,s,w,t,m,l₁,l₂,l₃} (P := P) M D' r c J (N.value i) := by
  obtain ⟨z, hz⟩ := N.proportional M hu i (OrbitalSpace.representative (orbitIndex i))
    (Quotient.exact (OrbitalSpace.representative_spec (orbitIndex i)).symm)
  exact ⟨⟨orbitIndex i, z, hz, hw⟩, ho⟩

variable [CharZero F]

theorem AtPoint.normalized {η : Dist B}
    (h : AtPoint.{u,v,s,w,t,m,l₁,l₂,l₃} (P := P) M D' r c J η)
    (hb : Builds (P := P) M D' S)
    (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j) (hS : SeparatesConstants F S) :
    r.Normalized.{w,t,m,l₁,l₂,l₃} c J (P.r η) := by
  obtain ⟨hn, hb⟩ := hb
  obtain ⟨⟨k, z, rfl, hw⟩, hc⟩ := h
  obtain ⟨ho, he⟩ := hc.compare joins
  rw [Ordinary.r, hb, LinearMap.comp_apply]
  apply M.normalized_of_shifted joins hS ho
  filter_upwards [he] with a ha
  rw [D'.sum_on_orbit]
  exact Finset.sum_congr rfl fun R _ => congrArg₂ (· * ·) (hw R a) (ha R).symm

end ShiftedIntegrals
end Langlands.Endoscopy.Weighted
