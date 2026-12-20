import Langlands.Endoscopy.Weighted.ClassRestriction
import Langlands.Endoscopy.Weighted.RefinedUnit
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaarProof
import Langlands.Endoscopy.Weighted.LeviDescentProof

/-! # The integral expansion at one surviving class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction ActionOrbital CentralProjection
open scoped ENNReal

universe u v w t e l s a b i j k z d p q r

namespace LieSumData

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Y : Type p} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [MeasurableSpace Y] [MeasurableAdd Y]
  {H : Type d} [Group H] [MeasurableSpace H] [MulAction H Y]

/-- Data for Levi descent of a single weight on the covering group, with
its Levi point specified by an index of the weighted Lie sum. -/
structure FaceData (B : LieSumData.{t,a,b,i,j,k} F) (m : B.Measures) (c : B.C)
    (z : Y) [MeasurableSpace (LeftQuotient (stabilizer H z))]
    (ν : Measure (LeftQuotient (stabilizer H z))) (lat : Set Y)
    (Z : LeftQuotient (stabilizer H z) → B.I → B.V) where
  e : B.L →ₗ⁅F⁆ Y
  point : e (B.point c) = z
  lattice : B.U = e ⁻¹' lat
  f : B.G →* H
  equivariant : ∀ g x, f g • e x = e (g • x)
  regular : lieDiscriminant F z ≠ 0
  U : Subgroup H
  K : Subgroup H
  du : Measure U
  dk : Measure K
  prob : IsProbabilityMeasure dk
  iwasawa : IwasawaQuotientFormula f (stabilizer H z) (stabilizer B.G (B.point c))
    (by rw [← point]; exact stabilizer_map_le f e equivariant _) U K ν (m.ν c) du dk
  n : Submodule F Y
  dn : Measure n
  measurable : MeasurableSet lat
  invariant : ∀ h ∈ K, ∀ y : Y, h • y ∈ lat ↔ y ∈ lat
  split : ∀ (x : B.L) (N : Y), N ∈ n → (e x + N ∈ lat ↔ e x ∈ lat ∧ N ∈ lat)
  volume : dn {N | (N : Y) ∈ lat} = 1
  change : ∀ (g : B.G) (φ : Y → ℝ≥0∞), Measurable φ →
    ∫⁻ h, φ ((h : H)⁻¹ • e (g⁻¹ • B.point c) - e (g⁻¹ • B.point c)) ∂du =
      ENNReal.ofReal (lieDiscriminantFactor F (B.point c) / lieDiscriminantFactor F z) *
        ∫⁻ N, φ N ∂dn
  weight : ∀ (g : B.G) (h : U) (a : K),
    arthurWeight B.μ (Z (Quotient.mk _ (f g * ((h : H) * a)))) =
      arthurWeight B.μ (B.Y c (Quotient.mk _ g))
  weight_meas : Measurable (fun q => arthurWeight B.μ (Z q))
  levi_meas : Measurable (fun p => arthurWeight B.μ (B.Y c p))
  test_meas : Measurable (orbitFunction H z (unitTest lat))
  levi_test : Measurable (orbitFunction B.G (B.point c) (unitTest B.U))

/-- The normalized integral for this weight is the term at the specified index. -/
theorem FaceData.term {B : LieSumData.{t,a,b,i,j,k} F} {m : B.Measures} {c : B.C}
    {z : Y} [MeasurableSpace (LeftQuotient (stabilizer H z))]
    {ν : Measure (LeftQuotient (stabilizer H z))} {lat : Set Y}
    {Z : LeftQuotient (stabilizer H z) → B.I → B.V} (A : B.FaceData m c z ν lat Z) :
    weightedLieIntegral F H z ν B.μ Z (unitTest lat) = B.term m c := by
  rcases A with ⟨e, rfl, hlat, f, he, hreg, U, K, du, dk, hp, hi, n, dn, hmeas, hinv,
    hsplit, hvol, hchange, hw, hwm, hlm, ht, hlt⟩
  rw [LieSumData.term, hlat]
  rw [hlat] at hlt
  exact leviDescent e f he (B.point c) hreg ν (m.ν c) U K du dk hi n dn lat hmeas hinv
    hsplit hvol hchange B.μ B.μ Z (B.Y c) hw hwm hlm ht hlt

end LieSumData

namespace LieDescentRow

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Y : Type p} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [MeasurableSpace Y] [MeasurableAdd Y]
  {H : Type d} [Group H] [MeasurableSpace H] [MulAction H Y]
  {Λ : Type z}

/-- One parabolic descent per summand, all on the same covering orbit. -/
structure Faces (W : Λ → LieDescentRow.{t,a,b,i,j,k} F) (idx : ∀ L, (W L).D.C)
    (z : Y) [MeasurableSpace (LeftQuotient (stabilizer H z))]
    (ν : Measure (LeftQuotient (stabilizer H z))) (lat : Set Y) where
  Z : ∀ L, LeftQuotient (stabilizer H z) → (W L).D.I → (W L).D.V
  data : ∀ L, (W L).D.FaceData (W L).m (idx L) z ν lat (Z L)
  integrable : ∀ L, Integrable (arthurIntegrand (W L).D.μ (Z L)
    (orbitFunction H z (unitTest lat))) ν

namespace Faces

variable [Fintype Λ] {W : Λ → LieDescentRow.{t,a,b,i,j,k} F} {idx : ∀ L, (W L).D.C}
  {z : Y} [MeasurableSpace (LeftQuotient (stabilizer H z))]
  {ν : Measure (LeftQuotient (stabilizer H z))} {lat : Set Y} (A : Faces W idx z ν lat)

def weight (q : LeftQuotient (stabilizer H z)) : ℂ :=
  ∑ L, (W L).scalar * (arthurWeight (W L).D.μ (A.Z L q) : ℂ)

theorem integral :
    (lieDiscriminantFactor F z : ℂ) *
      (∫ q, orbitFunction H z (unitTest lat) q * A.weight q ∂ν) =
        ∑ L, (W L).scalar * (W L).D.term (W L).m (idx L) := by
  let f := orbitFunction H z (unitTest lat)
  have hs (q : LeftQuotient (stabilizer H z)) :
      orbitFunction H z (unitTest lat) q * A.weight q =
        ∑ L, (W L).scalar * arthurIntegrand (W L).D.μ (A.Z L) f q := by
    rw [weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp only [arthurIntegrand, f]
    rw [mul_comm _ ((W L).scalar * _), mul_assoc]
  simp_rw [hs]
  rw [integral_finsetSum _ fun L _ => (A.integrable L).const_mul (W L).scalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [integral_const_mul, mul_left_comm, ← (A.data L).term]
  rfl

end Faces
end LieDescentRow

namespace Unramified

open SimultaneousTransfer _root_.Topology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe h₀ h₁ h₂ h₃

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
  {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
  {Λ : Type z} [Fintype Λ] {D : SurvivingClasses P j ι}
  {W : Λ → LieDescentRow.{t,a,b,i,j,k} F}

namespace ClassDescent

/-- Restriction to a centralizer and projection to its simply connected
cover at one surviving representative. The covering weights come with
their parabolic data and a pointwise comparison with the original weight. -/
structure IntegralData (C : ClassDescent D W) (y : Fin n) (x : ι y)
    (G : Type q) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (V : Type r) [MulAction G V]
    (H : Type d) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] (Y : Type p) [LieRing Y] [LieAlgebra F Y]
    [FiniteDimensional F Y] [MeasurableSpace Y] [MeasurableAdd Y] [MulAction H Y] where
  A : C.UnitData ⟨y,x⟩
  realizes : A.Realizes
  e : G →* P.R.G
  closed : IsClosedEmbedding e
  X : V
  k : Set V
  stabilizer_eq : D.moved ⟨y,x⟩ = (stabilizer G X).map e
  dg : Measure G
  haar : dg.IsHaarMeasure
  m : OrbitMeasure dg (stabilizer G X)
  mass : dg (A.U.K.comap e : Set G) = 1
  push : A.moved.dh.map Subtype.val = m.dh.map (fun t : stabilizer G X => e t)
  support : ∀ g, A.U.test P.R.space (P.R.space.conj g (D.ϕ ⟨y,x⟩)) ≠ 0 →
    ∃ d : G, ∃ κ ∈ A.U.K, g = e d * κ
  test : ∀ d, A.U.test P.R.space (P.R.space.conj (e d) (D.ϕ ⟨y,x⟩)) =
    ActionOrbital.unitTest k (d⁻¹ • X)
  integrable : Integrable (fun q => orbitFunction G X (ActionOrbital.unitTest k) q *
    restrictedWeight e stabilizer_eq C.ω A.moved_trivial A.weight
      (fun h => A.left _ (UnitData.moved_mem h)) q) m.ν
  r : (C.A y).R →* G
  incl : e.comp r = (C.A y).incl
  J : H →* G
  normal : J.range.Normal
  continuous : Continuous J
  trivial : ∀ h, C.ω (e (J h)) = 1
  le : stabilizer G X ≤ r.range
  comap : (stabilizer G X).comap r = stabilizer (C.A y).R ((C.A y).X x)
  image : (C.A y).π.range = J.range.comap r
  generates : GeneratesModuloCover J r.range
  pr : V → Y
  equivariant : ∀ h v, pr (J h • v) = h • pr v
  injective : Set.InjOn pr (orbit G X)
  lat : Set Y
  lattice : ∀ d : G, d • X ∈ k ↔ pr (d • X) ∈ lat
  z : (C.A y).orbit x → Y
  point : ∀ c, z c = pr ((RefinedUnit.rep r (C.A y).π ((C.A y).X x) c).val⁻¹ • X)
  disc : ∀ c, twistedDiscriminantFactor F A.σ = lieDiscriminantFactor F (z c)
  ν : ∀ c, Measure (LeftQuotient (stabilizer H (z c)))
  normalization : ∀ c, NormalizedHaar.{h₀,q,h₁,d,h₂,h₃} J (stabilizer G X)
    (stabilizer H (z c)) (RefinedUnit.rep r (C.A y).π ((C.A y).X x) c) m.ν (ν c)
  faces : ∀ c, LieDescentRow.Faces W (fun L => C.classes y L ⟨x,c⟩) (z c) (ν c) lat
  height : ∀ c h, (faces c).weight (Quotient.mk _ h) = A.weight (e (J h))

end ClassDescent

/-- Integral expansion of §4.4 for one original rational class. -/
def ClassIntegralStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Fin n → Type s} [∀ y, Fintype (ι y)]
    {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular}
    {Λ : Type z} [Fintype Λ] {D : SurvivingClasses P j ι}
    {W : Λ → LieDescentRow.{t,a,b,i,j,k} F} (C : ClassDescent D W) (y : Fin n) (x : ι y),
    P.Comparison →
    ∀ {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
      [SecondCountableTopology G] {V : Type r} [MulAction G V]
      {H : Type d} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
      [SecondCountableTopology H] {Y : Type p} [LieRing Y] [LieAlgebra F Y]
      [FiniteDimensional F Y] [MeasurableSpace Y] [MeasurableAdd Y] [MulAction H Y],
      ClassDescent.IntegralData.{u,v,w,t,e,l,s,a,b,i,j,k,z,d,p,q,r,h₀,h₁,h₂,h₃}
        C y x G V H Y →
      C.integral ⟨y,x⟩ = ∑ c, (C.ω ((C.A y).transporter x c) : ℂ) * ∑ L,
        (W L).scalar * (W L).D.term (W L).m (C.classes y L ⟨x,c⟩)

end Unramified
end Langlands.Endoscopy.Weighted
