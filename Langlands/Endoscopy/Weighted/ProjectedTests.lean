import Langlands.Endoscopy.Weighted.ShiftedIntegrals

/-! # Test-linear integrals of the projected weights on a height orbit -/

noncomputable section
open Classical Filter Topology MeasureTheory Module Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted
open GMFamily GMFamily.RootRestriction Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m w v y z
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X}
  {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B} {P : MovingOrbit F I B Z}
  {M : OrbitMeasure dg Z}

namespace Unramified.UnitDeformation
variable (D : UnitDeformation.{t,w,v} S P U M) (R : leviSpaces D.Φ D.a) (a : Torus F I)

/-- Test dependence of the integrand before integration on the centralizer quotient. -/
def testIntegrand : (X → ℂ) →ₗ[ℂ] LeftQuotient Z → ℂ where
  toFun f := twistedIntegrand B (P.p a) Z (P.hp a) P.ω P.hω f
    (fun g => twistedWeight D.Φ R.val (D.T R g)) (D.invariant R)
  map_add' f g := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (f (B.conj x (P.p a)) + g (B.conj x (P.p a))) * (P.ω x : ℂ) *
        twistedWeight D.Φ R.val (D.T R x) = _
      rw [add_mul, add_mul]
      rfl
  map_smul' c f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change (c • f (B.conj x (P.p a))) * (P.ω x : ℂ) * twistedWeight D.Φ R.val (D.T R x) = _
      rw [smul_mul_assoc, smul_mul_assoc]
      rfl

def integrableTests : Submodule ℂ (X → ℂ) where
  carrier := {f | Integrable (D.testIntegrand R a f) M.ν}
  zero_mem' := by
    change Integrable (D.testIntegrand R a 0) M.ν
    rw [map_zero]
    exact integrable_zero _ _ _
  add_mem' := by
    intro f g hf hg
    change Integrable (D.testIntegrand R a (f + g)) M.ν
    rw [map_add]
    exact Integrable.add hf hg
  smul_mem' := by
    intro c f hf
    change Integrable (D.testIntegrand R a (c • f)) M.ν
    rw [map_smul]
    exact Integrable.smul c hf

def integrateTests : D.integrableTests R a →ₗ[ℂ] ℂ where
  toFun f := (twistedDiscriminantFactor F (D.σ a) : ℂ) *
    ∫ q, D.testIntegrand R a f.val q ∂M.ν
  map_add' f g := by
    simp only [Submodule.coe_add, map_add, Pi.add_apply, integral_add f.property g.property, mul_add]
  map_smul' c f := by
    simp only [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply, integral_smul,
      RingHom.id_apply, mul_smul_comm]

/-- Extension for the full function space in the type of ordinary forms. -/
def projectedTest : (X → ℂ) →ₗ[ℂ] ℂ := (D.integrateTests R a).exists_extend.choose

theorem projectedTest_eq {f : X → ℂ} (hf : Integrable (D.testIntegrand R a f) M.ν) :
    D.projectedTest R a f = (twistedDiscriminantFactor F (D.σ a) : ℂ) *
      ∫ q, D.testIntegrand R a f q ∂M.ν :=
  LinearMap.congr_fun (D.integrateTests R a).exists_extend.choose_spec
    (⟨f, hf⟩ : D.integrableTests R a)

variable [TopologicalSpace X] [T2Space X] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [dg.IsHaarMeasure] {D}

theorem HasCharts.integrable (h : D.HasCharts.{t,m,w,v,y,z}) :
    ∀ᶠ a in 𝓝[positions F S] 1, D.IntegrableAt a := by
  obtain ⟨M', _, _, _, _, _, _, _, _, C, _, _, _, _, _, _, _, _, L, H, A, J, dm, _, dc, _,
    OL, j, ML, W, OH, q, CH, W', Y, _, _, V, A₀, _, _, _, π, ι, p, b, N, a,
    hB, hV, hπ, hc, hl, hr, hN, hi, hb, hp, hint, hd, T, hT, hs, hex⟩ := h
  exact (movingUnitTerm.{t,m,w,v,y,z,t,v,t} F I S W W' D V π ι p b N a
    hB hV hπ hc hl hr hN hi hb hp hint hd T hT hs hex).1

theorem HasCharts.projectedTest_eq (h : D.HasCharts.{t,m,w,v,y,z}) :
    ∀ᶠ a in 𝓝[positions F S] 1, ∀ R, D.projectedTest R a (U.test B) = D.value R a := by
  filter_upwards [h.integrable] with a ha R
  exact D.projectedTest_eq R a (ha R)

end Unramified.UnitDeformation

namespace LeviRootRow.HeightOrbit
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {L H : ι} {T : LeviRootRow A H}
  {Ω : Type} [Fintype Ω] {x : Ω → E} {χ : Ω → I → ℤ}
  (O : T.HeightOrbit L F I U M) (r : T.RootList L S x χ) (c : Ω → ℝ)
  (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j)

def intervalTest (R : segment L H) (a : Torus F I) : (X → ℂ) →ₗ[ℂ] ℂ :=
  (O.deformation r c).projectedTest ((O.embedding r c joins).equiv R) a

variable [TopologicalSpace X] [T2Space X] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [dg.IsHaarMeasure]

theorem ordinary_test (h : (O.deformation r c).HasCharts.{t,m,w,v,y,z}) (R : segment L H) :
    ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a
      (O.intervalTest r c joins R a (U.test B)) := by
  let Q := (O.embedding r c joins).equiv R
  have he : Q.val = A.flat R.val := by
    change mapSub (φ := (LinearIsometry.id : E →ₗᵢ[ℝ] E)) (A.flat R.val) = _
    ext z
    exact mem_mapSub_iff (φ := LinearIsometry.id) (V := A.flat R.val) (x := z)
  filter_upwards [h.projectedTest_eq] with a ha
  rw [← he]
  exact ⟨O.projected Q, O.projects Q, O.invariant Q, ha Q⟩

theorem common_test (h : (O.deformation r c).HasCharts.{t,m,w,v,y,z})
    {J : ↥(segment L H) → Torus F I → ℂ}
    (hj : ∀ R, ∀ᶠ a in 𝓝[positions F S] 1, O.OrdinaryAt (A.flat R.val) a (J R a)) :
    r.CommonOrbit.{w,t,m,v,y,z} c J (fun R a => O.intervalTest r c joins R a (U.test B)) :=
  ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, X, inferInstance, inferInstance, B, U, Z, dg, inferInstance,
    M, O, h, hj, O.ordinary_test r c joins h⟩

end LeviRootRow.HeightOrbit
end Langlands.Endoscopy.Weighted
