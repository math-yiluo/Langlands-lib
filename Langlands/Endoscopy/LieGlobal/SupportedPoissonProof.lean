import Langlands.Endoscopy.LieGlobal.SupportedPoisson
import Langlands.Endoscopy.LieGlobal.OrbitalPoissonProof
import Langlands.Endoscopy.LieGlobal.ToralDescentProof
import Langlands.Endoscopy.LieGlobal.EllipticDescentProof

/-! # Choosing precisely the contributing rational classes in orbital Poisson summation -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {n : ℕ} {f : Additive (lieKernel G (Adeles k)) → ℂ}

local notation "V" => Additive (lieKernel G k)
local notation "H" => normOneSubgroup k G

/-- Choose a representative having a nonzero value in each contributing class. -/
theorem exists_contributing_representatives (c : Lie.FiniteCoordinates G n)
    (f : Additive (lieKernel G (Adeles k)) → ℂ) :
    ∃ (I : Type u) (_ : Countable I) (r : I → V), CoversLieOrbits f r ∧
      ∀ i, ∃ g : H, conjugateValue g.val⁻¹ f (r i) ≠ 0 := by
  let : Countable (V) := (lieRow c (.of k k)).injective.countable
  let B := Quotient (rationalLieOrbits G)
  let q : V → B := Quotient.mk (rationalLieOrbits G)
  let P (X : V) := ∃ g : H, conjugateValue g.val⁻¹ f X ≠ 0
  let I := {b : B // ∃ X : V, q X = b ∧ P X}
  let r (i : I) : V := i.property.choose
  have hr (i : I) : q (r i) = i.val ∧ P (r i) := i.property.choose_spec
  refine ⟨I, inferInstance, r, ⟨?_, ?_⟩, fun i => (hr i).2⟩
  · intro i j hij
    exact Subtype.ext ((hr i).1.symm.trans ((Quotient.sound hij).trans (hr j).1))
  · intro g X hX
    let i : I := ⟨q X, X, rfl, g, hX⟩
    exact ⟨i, Quotient.exact (hr i).1⟩

variable [LocallyOfFiniteType G.X.hom]

theorem HasEllipticProjection.elliptic (hf : HasEllipticProjection f) :
    EllipticContributions f := by
  obtain ⟨K, hK, aK, hchar, π, ha, hp⟩ := hf
  let : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
    infer_instance
  exact ellipticDescent π (Lie.kernelBaseChangeLieEquiv k K G).symm f hp

omit [LocallyOfFiniteType G.X.hom] in
theorem HasEllipticCentralizer.toral {K : Type u} [Field K]
    {T : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom T.X.hom]
    {Y : Additive (lieKernel T K)} (h : HasEllipticCentralizer Y) :
    HasToralCentralizer Y := by
  obtain ⟨C, i, _, _, _, _, hi, hC, _⟩ := h
  exact ⟨C, i, hi, hC⟩

theorem HasEllipticProjection.toral (hf : HasEllipticProjection f)
    {X : V} (hX : ∃ g : H, conjugateValue g.val⁻¹ f X ≠ 0) : HasToralCentralizer X := by
  obtain ⟨K, hK, aK, hchar, π, ha, hp⟩ := hf
  obtain ⟨g, hg⟩ := hX
  exact (toralDescent π X g.val⁻¹ (hp _ hg).toral).1

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

set_option maxHeartbeats 800000 in
theorem supportedOrbitSum (hG : IsConnectedReductive G) (c : Lie.FiniteCoordinates G n)
    (hf : HasEllipticProjection f) {s : ℂ} (hs : HasLieOrbitalExpansion.{u,u} f s) :
    HasSupportedOrbitSum f s := by
  obtain ⟨I, hI, r, hr, hn⟩ := exists_contributing_representatives c f
  have ht (i : I) := hf.toral (hn i)
  let M (i : I) := Classical.choice ((lieOrbital hG c (r i)).2.2.1 (ht i).commute)
  obtain ⟨hi, hsum⟩ := hs r hr M
  refine ⟨I, hI, r, M, hr, fun i => ⟨hn i, ht i, (hi i).1, ?_⟩, hsum⟩
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (M i).rational_compatible.nonzero)
    ((hi i).2 (hn i))

theorem supportedPoisson : SupportedPoissonStatement.{u} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he'
  obtain ⟨hs, hs'⟩ := orbitalPoisson.{u,u} hG c B hB ψ hψ f hf he.elliptic he'.elliptic
  exact ⟨supportedOrbitSum hG c he hs, supportedOrbitSum hG c he' hs'⟩

end Langlands.Endoscopy.LieGlobal
