import Langlands.Endoscopy.Weighted.ReferenceIntegralRoots
import Langlands.Endoscopy.Weighted.ReferenceLocalInvariant
import Langlands.Endoscopy.Weighted.DiagramReferenceGenerators
import Langlands.Endoscopy.Weighted.DiagramFrameAction

/-! # Integral reference representatives and unramified period evaluations -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair
open Principal IsWeilProjection LocalGalois.Separable groupCohomology
open scoped Classical MatrixGroups
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}
  {I M N : Type} [AddCommGroup M] [AddCommGroup N]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair.{0,0,0,0,0,0,0,0,0,0} W (SeparableClosure F)ˣ ι}
  {p : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection p)
  (C : PeriodChart Q P.E χ) (b : Q.Base)
local notation "Ω" => SeparableClosure F

/-- Integral subgroup in the adjoint ambient group, tested on simple root subgroups. -/
structure IntegralChart where
  K : Subgroup P.geom.J'
  root : b.support → Ω → P.geom.J'
  mem : ∀ i t, root i t ∈ K ↔ sepClosureValuation F t ≤ 1
  scale : ∀ i v t, P.geom.ad v * root i t * (P.geom.ad v)⁻¹ =
    root i ((C.geo.root i.val v).val * t)
  proj : ∀ u, P.geom.ad (C.g.π u) = P.geom.π (P.geom.j u)
  twist : ∀ k ∈ K, P.geom.θ k ∈ K
  origin : P.geom.s ∈ K

namespace IntegralChart
variable {C b} (A : IntegralChart C b)

private theorem bound {v : P.V} (h : P.geom.ad v ∈ A.K) (i : b.support) :
    sepClosureValuation F (C.geo.root i.val v).val ≤ 1 := by
  have hu : A.root i 1 ∈ A.K := (A.mem i 1).mpr (map_one _).le
  have ht := A.K.mul_mem (A.K.mul_mem h hu) (A.K.inv_mem h)
  rwa [A.scale,mul_one,A.mem] at ht

theorem unit {v : P.V} (h : P.geom.ad v ∈ A.K) (i : b.support) :
    C.geo.root i.val v ∈ integralUnits F := by
  have h' := A.bound (v := v⁻¹) (by rw [map_inv]; exact A.K.inv_mem h) i
  let a := C.geo.root i.val v
  have he : sepClosureValuation F a.val * sepClosureValuation F (a⁻¹).val = 1 := by
    rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
  rw [map_inv] at h'
  change sepClosureValuation F a.val = 1
  refine le_antisymm (A.bound h i) ?_
  exact he.symm.trans_le (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left h' (show 0 ≤ sepClosureValuation F a.val from zero_le))

/-- A torus translate of the geometric representative over the unramified field.
Only its projection is required to lie in the integral subgroup. -/
structure Lift (d : IsWeilProjection p) where
  a : P.U
  regular : P.X.regular (P.x * P.X.boundary a).1
  integral : P.geom.π (P.geom.j a * P.geom.g) ∈ A.K
  frobenius : ∀ g, P.geom.π g ∈ A.K → P.geom.π (P.geom.σ d.φ • g) ∈ A.K
  fixed : ∀ i, d.degree i = 1 → P.geom.σ i • (P.geom.j a * P.geom.g) = P.geom.j a * P.geom.g

namespace Lift
variable {A d} (l : A.Lift d) (gn : ∀ g, P.geom.n g = 1 ∧ P.geom.m g = 1)
include gn

theorem geometric (i : W) (hi : d.degree i = 1) : (P.translate l.a l.regular).x.1 i = 1 := by
  apply P.geom.inj
  change P.geom.j ((P.x * P.X.boundary l.a).1 i) = P.geom.j 1
  erw [(P.geom.translate l.a).ratio i,map_one]
  change normalizerRatio (P.geom.σ i) (P.geom.n i) (P.geom.m i) (P.geom.j l.a * P.geom.g) = 1
  rw [normalizerRatio,(gn i).1,(gn i).2,l.fixed i hi,inv_one,one_mul,mul_one,mul_inv_cancel]

theorem roots : PeriodChart.UnitRoots (P := P.translate l.a l.regular) C b d.φ where
  frobenius i := by
    refine A.unit (v := C.g.π ((P.x * P.X.boundary l.a).1 d.φ)) ?_ i
    rw [A.proj]
    erw [(P.geom.translate l.a).ratio d.φ]
    change P.geom.π (normalizerRatio (P.geom.σ d.φ) (P.geom.n d.φ) (P.geom.m d.φ)
      (P.geom.j l.a * P.geom.g)) ∈ A.K
    rw [normalizerRatio,(gn d.φ).1,(gn d.φ).2,inv_one,one_mul,mul_one,map_mul,map_inv]
    exact A.K.mul_mem (l.frobenius _ l.integral) (A.K.inv_mem l.integral)
  point i := by
    refine A.unit (v := (P.x * P.X.boundary l.a).2) ?_ i
    erw [(P.geom.translate l.a).point]
    exact A.K.mul_mem (A.K.mul_mem l.integral A.origin) (A.K.inv_mem (A.twist _ l.integral))

end Lift
end IntegralChart

/-- Inertia tests on dual root groups and equivariance on simple coroots. -/
structure DualInertia where
  cover : C.dual.Cover
  equiv : ∀ g (k : b.support) t,
    cover.π (P.Y.act₀ g (C.dual.coroot k.val t)) = P.Y.act₁ g (cover.π (C.dual.coroot k.val t))
  right : b.support → SL(2,ℂ) →* P.dual.J
  generate : Subgroup.closure (Set.range (fun x : b.support × SL(2,ℂ) => right x.1 x.2)) = ⊤
  dual : ∀ i, d.degree i = 1 → ∀ k, WordFrame.OnRootGroups (right k) (P.dual.σ i) (RingHom.id ℂ)

namespace DualInertia
variable {C b d} (B : DualInertia d C b) (dn : ∀ g, P.dual.n g = 1 ∧ P.dual.m g = 1)
  (c : PhaseCoordinates w) {i : W} (hi : d.degree i = 1)
include dn hi B

theorem parameter : P.z.1 i = 1 := by
  apply P.dual.inj
  rw [P.dual.ratio,normalizerRatio,(dn i).1,(dn i).2,
    WordFrame.trivial_of_generators B.right B.generate _ (B.dual i hi),
    inv_one,one_mul,mul_one,mul_inv_cancel,map_one]

theorem dual₀ (v : P.R) : P.Y.act₀ i v = v := by
  apply P.dual.inj
  rw [P.dual.action,(dn i).1,WordFrame.trivial_of_generators B.right B.generate _ (B.dual i hi),
    inv_one,one_mul,mul_one]

variable [Fintype I]

theorem dual₁ (v : P.S) : P.Y.act₁ i v = v := by
  obtain ⟨u,rfl⟩ := B.cover.surjective_units (Q := Q.flip) b v
  rw [← B.cover.equivariant_of_simple (Q := Q.flip) b B.equiv,B.dual₀ dn hi]

include c in
theorem logarithm₀ (v : P.A) : P.L.act₀ i v = v := by
  refine c.logs.unique₀ (Q := Q.flip) (c.logs.divisible₀ (Q := Q.flip) b C.l) b C.l
    C.ex B.cover (P.L.act₀ i).toMonoidHom (MonoidHom.id _) ?_ v
  intro x
  change P.p.f₀ (P.L.act₀ i x) = P.p.f₀ x
  rw [P.p.eq₀,B.dual₀ dn hi]

include c in
theorem logarithm₁ (v : P.B) : P.L.act₁ i v = v := by
  refine c.logs.unique₁ (c.logs.divisible₁ (Q := Q.flip) b C.l)
    C.ex (P.L.act₁ i).toMonoidHom (MonoidHom.id _) ?_ v
  intro x
  change P.p.f₁ (P.L.act₁ i x) = P.p.f₁ x
  rw [P.p.eq₁,B.dual₁ dn hi]

end DualInertia

variable [Fintype I]
namespace IntegralChart.Lift
variable {C b d} {A : IntegralChart C b} (l : A.Lift d) (B : DualInertia d C b)
  (gn : ∀ g, P.geom.n g = 1 ∧ P.geom.m g = 1) (dn : ∀ g, P.dual.n g = 1 ∧ P.dual.m g = 1)
  (c : PhaseCoordinates w)

def unramified : (P.translate l.a l.regular).Unramified where
  degree := d.degree
  φ := d.φ
  lift := d.lift
  geometric := l.geometric gn
  dual _ hi := B.parameter dn hi
  first _ hi := B.logarithm₀ dn c hi
  second _ hi := B.logarithm₁ dn c hi

include l B gn dn c in
theorem scalar (hc : χ c.period = MonoidHom.id Ωˣ) (wt : C.dual.Weights b)
    (ha : ∀ (g : W) (a : Ωˣ), Units.map (p g).toMonoidHom a = g • a)
    (r : LocalLogs p P.X P.p P.x P.z) : P.arithmeticScalar d ha r = 1 := by
  rw [P.arithmeticScalar_eq_one]
  exact P.continuous_shift_zero d ha r l.a l.regular (l.unramified B gn dn c) rfl
    ((l.roots gn).integral wt c hc)

end IntegralChart.Lift
end Langlands.Endoscopy.Weighted.WeylCup.WordPair
