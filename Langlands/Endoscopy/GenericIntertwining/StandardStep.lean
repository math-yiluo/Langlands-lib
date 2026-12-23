import Langlands.Endoscopy.GenericIntertwining.StandardReturn
import Langlands.Endoscopy.GenericIntertwining.StandardDomain
import Langlands.Endoscopy.GenericIntertwining.CentralShift

/-! # A simultaneous triple of standard operators in the original Weyl models -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Lift

universe u v v'

variable {G : Type u} [Group G] [TopologicalSpace G] {D E : Parabolic G} (a : Lift D E)

/-- Insert a trivial lift before a single Weyl operator. -/
def unitShift (D : Parabolic G) : CentralShift D := ⟨1, one_mem _⟩

def unitProduct : LiftProduct (unitShift D).conjugator.toLift a a :=
  ⟨1, one_mem _, by change a.rep = a.rep * 1 * 1; simp⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type v'} [AddCommGroup W] [Module ℂ W]

/-- A canonical inducing-space comparison for a representation taken from
the middle Levi by pullback. -/
def pullEquiv (B : Representation ℂ E.M W) :
    (a.act (B.comp a.levi.toMonoidHom)).Equiv B :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ W) (by
    intro m
    apply LinearMap.ext
    intro x
    change B (a.levi (a.levi.symm m)) x = B m x
    rw [a.levi.apply_symm_apply])

omit [LocallyCompactSpace G] in
theorem smooth_of_equiv {π : Representation ℂ D.M V} {B : Representation ℂ E.M W}
    (e : (a.act π).Equiv B) (h : IsSmooth B) : IsSmooth π := by
  have h' := isSmooth_of_injective e.toIntertwiningMap e.toLinearEquiv.injective h
  have h'' := isSmooth_comp a.levi.toMonoidHom a.levi.continuous h'
  have he : (a.act π).comp a.levi.toMonoidHom = π := by
    apply MonoidHom.ext
    intro x
    change π (a.levi.symm (a.levi x)) = π x
    rw [a.levi.symm_apply_apply]
  rwa [he] at h''

end Langlands.Endoscopy.GenericIntertwining.Lift


open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicOppositeCanonicalScalar
open StandardIntertwining OrderedSubgroupFactorization QuotientIntegration
open Aubert.General Induction HarmonicAnalysis

universe u v v'

set_option maxHeartbeats 120000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  dynamicOppositeCanonicalScalarSecondCountableTopology
  dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open ClassicalTable SignedPermutation RelativeRoot

section Product

variable {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m} {r : Root m}
    {C : CompactModel i} {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)} {p : LiftProduct a b w}

/-- With no first inversions there are no scalar coordinates in the first integral. -/
theorem Positions.dimension_zero (P : Positions i s t e χ ψ ξ a.rep b.rep)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (hi : IsSplitTorus S.toGrp)
    (hv : inversions v = ∅) : inversionDimension a = 0 := by
  have he : crossings i s t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro α ⟨hα, hs, ht⟩
    rcases H α hα with ⟨h, -, -⟩ | ⟨j, c, hx, hy, -⟩
    · exact (ne_of_lt hs) h
    rw [hx] at hs
    rw [hy] at ht
    have hc := pos_of_mul_pos_left ht ((d₁.positive_iff v j).mpr (by simp [hv])).le
    exact (not_lt_of_ge (mul_pos hc ((d₀.positive_iff _ _).mpr (by simp))).le) hs
  change betweenDimension (moved χ a.rep) ψ = 0
  rw [P.source, P.middle, betweenDimension_eq hi, he]
  simp

variable [MeasurableSpace k] [BorelSpace k] {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    {X : w.Segment ρ V} {q : p.Split X}

/-- The product formula only needs the intrinsic integral hypotheses. The
partition of scalar coordinates into labels may be chosen for this move. -/
theorem IntegralStep.eq_comp (I : IntegralStep T μ₀ q v σ) (move : MaximalMove v σ r) :
    X.J = ((datum ξ).map (p.align X.π)).comp (q.second.comp q.first) := by
  obtain ⟨n, hn⟩ : ∃ n : Root m → ℕ, (∑ j ∈ inversions v, n j) = inversionDimension a := by
    rcases (inversions v).eq_empty_or_nonempty with hv | ⟨j, hj⟩
    · exact ⟨fun _ => 0, by
        rw [hv, Finset.sum_empty, I.positions.dimension_zero I.pairings C.level.torus.isSplitSubtorus.1 hv]⟩
    · exact ⟨fun l => if l = j then inversionDimension a else 0, by simp [hj]⟩
  let n' := Function.update n r (inversionDimension b)
  have ha : (∑ j ∈ inversions v, n' j) = inversionDimension a := by
    refine (Finset.sum_congr rfl ?_).trans hn
    exact fun j hj => Function.update_of_ne (fun h : j = r => move.inversions_eq.2 (h ▸ hj)) _ _
  exact (I.entryStep move n' ha (Function.update_self _ _ _)).eq_comp C.level move

end Product

namespace CompactModel

variable {s t e : cocharacterLattice S} {m : ℕ}
    {d₀ d₁ d₂ : BlockWeights m} {v σ : SignedPermutation m}
    (C : CompactModel i) (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    {w : Lift (datum χ) (datum ξ)} (p : LiftProduct a b w)
    (P : Positions i s t e χ ψ ξ a.rep b.rep)
    [MeasurableSpace k] [BorelSpace k] (μ₀ : AdditiveHaarMeasure k)
    (A : SmoothRep.{0,u,v'} ℂ (levi ψ)) (z : C.tripleDomain a b P A)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (datum χ).M V}
    (ε : (a.act π).Equiv (A.twist (parameterTransport ψ z.val).val.toMonoidHom
      (unramifiedCharacter_isOpen_ker (leviNormCharacters ψ) (parameterTransport ψ z.val))).representation)
    {U : Subgroup (RationalPoint k G.X)} {ρ : U →* ℂˣ}
    (L : Whittaker.functionals U ρ ((datum χ).ind π))
    (R : Whittaker.functionals U ρ ((datum ξ).ind (w.act π)))
    (M : Whittaker.functionals U ρ ((datum ψ).ind (a.act π)))

omit [LocallyOfFiniteType G.X.hom] [MeasurableSpace k] [BorelSpace k] in
private theorem unit_moved : moved ψ (Lift.unitShift (datum ψ)).conjugator.rep = ψ := by
  change moved ψ 1 = ψ
  simp only [moved, innerIso_one_hom, Category.comp_id]

/-- The composite lift uses the single pair between the outer parabolics. -/
def standardSegment : w.Segment ρ V :=
  ⟨π, C.returnPair a b p (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)
    rfl (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) rfl
    ⟨s, P.source⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, z.property.2.2⟩ ε, L, R⟩

/-- Both factors are computed at the very same parameter. -/
def standardSplit : p.Split (C.standardSegment a b p P μ₀ A z ε L R) where
  first := C.weylPair a ⟨s, P.source⟩ ⟨t, P.middle⟩ μ₀ A ⟨z.val, z.property.1⟩ ε
  second := C.returnPair (Lift.unitShift (datum ψ)).conjugator.toLift b b.unitProduct
    (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) rfl rfl unit_moved
    ⟨t, P.middle⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, z.property.2.1⟩
    (((Lift.unitShift (datum ψ)).identify (a.act π)).trans ε)
  mid := M

/-- Supply all three scalar-coordinate integrals, including smoothness
of the source representation, from the common parameter. -/
def standardIntegralStep (T : C.IntegralLift)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (hK : b.rep ∈ C.K) :
    IntegralStep T μ₀ (C.standardSplit a b p P μ₀ A z ε L R M) v σ where
  s := s
  t := t
  e := e
  d₀ := d₀
  d₁ := d₁
  d₂ := d₂
  positions := P
  pairings := H
  mem := hK
  smooth := a.smooth_of_equiv ε (A.twist _ _).isSmooth
  left := C.integrates_weylPair a ⟨s, P.source⟩ ⟨t, P.middle⟩ μ₀ A ⟨z.val, z.property.1⟩ ε T
  right := C.integrates_returnPair (Lift.unitShift (datum ψ)).conjugator.toLift b b.unitProduct
    (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩) rfl rfl unit_moved
    ⟨t, P.middle⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, z.property.2.1⟩
    (((Lift.unitShift (datum ψ)).identify (a.act π)).trans ε)
    T hK (P.torus_data p).2.2.1 (P.torus_data p).2.2.2.1
  total := C.integrates_returnPair a b p
    (centralizer_eq C.level (reverse b) ⟨e, P.target⟩ ⟨t, P.middle⟩)
    rfl (centralizer_eq C.level a ⟨s, P.source⟩ ⟨t, P.middle⟩) rfl
    ⟨s, P.source⟩ ⟨e, P.target⟩ μ₀ A ⟨z.val, z.property.2.2⟩ ε
    T hK (P.torus_data p).2.2.2.2 (P.torus_data p).2.2.2.1

include M in
/-- On the simultaneous domain the three standard operators obey the
product equation with the original representative correction. -/
theorem standardSegment_eq_comp (T : C.IntegralLift)
    (H : BlockPairings i s t e d₀ d₁ d₂ v σ) (hK : b.rep ∈ C.K)
    {r : Root m} (move : MaximalMove v σ r) :
    let q := C.standardSplit a b p P μ₀ A z ε L R M
    (C.standardSegment a b p P μ₀ A z ε L R).J =
      ((datum ξ).map (p.align π)).comp (q.second.comp q.first) :=
  (C.standardIntegralStep a b p P μ₀ A z ε L R M T H hK).eq_comp move

end CompactModel
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
