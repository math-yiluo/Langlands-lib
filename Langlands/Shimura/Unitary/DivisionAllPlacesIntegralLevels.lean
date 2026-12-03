import Langlands.Algebra.NumberFieldBrauerFiniteSupport
import Langlands.Algebra.SplitOrderIntegralChart
import Langlands.Global.FiniteAlgebraAdelicCoordinates
import Langlands.Global.AdelicIwasawaAssembly
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.Representation.Unramified.SphericalHeckeCommutativity
import Langlands.Topology.LocallyProfiniteProof

/-! # Spherical levels at almost all places of a division group -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CentralSimple Langlands.GeneralLinearGroup Module

namespace Langlands.Shimura.HarrisClozel.AllPlaces

open FiniteAlgebraUnits.PlaceChart

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "P" => Langlands.Global.FinitePlace F
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "K" => FiniteCompletion F
private abbrev completedIntegerSubring (p : P) : Subring (K p) :=
  (p.adicCompletionIntegers F).toSubring
local notation "O" => completedIntegerSubring
local notation "b" => Module.finBasis F A

private instance completedIntegerPID (p : P) : IsPrincipalIdealRing (O p) :=
  inferInstanceAs (IsPrincipalIdealRing (p.adicCompletionIntegers F))

private instance completedIntegerFraction (p : P) : IsFractionRing (O p) (K p) :=
  inferInstanceAs (IsFractionRing (p.adicCompletionIntegers F) (K p))

/-- Every open subgroup of the local points contains a compact open subgroup. -/
theorem exists_compactOpen_le (p : P) (U : OpenSubgroup (PlaceGroupPoints F G (.inr p))) :
    ∃ V : OpenSubgroup (PlaceGroupPoints F G (.inr p)),
      IsCompact (V : Set (PlaceGroupPoints F G (.inr p))) ∧ V ≤ U := by
  let : TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p)) := totallyDisconnectedSpace A p
  obtain ⟨V, hV, hVU⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (PlaceGroupPoints F G (.inr p))).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2
    (U : Set (PlaceGroupPoints F G (.inr p))) U.mem_nhds_one
  exact ⟨V, hV, hVU⟩

section Levels

variable [IsSimpleRing A]

private def locallyIntegralBasis (p : P) : Prop :=
  (∀ i j k : Fin (finrank F A), algebraMap F (K p) ((b).repr ((b) i * (b) j) k) ∈ O p) ∧
  (∀ i k : Fin (finrank F A), algebraMap F (K p) ((b).repr (regularTraceDualBasis b i) k) ∈ O p)

private theorem eventually_locallyIntegralBasis :
    ∀ᶠ p : P in cofinite, locallyIntegralBasis (A := A) p := by
  refine Eventually.and ?_ ?_
  · exact eventually_all.mpr fun i : Fin (finrank F A) =>
      eventually_all.mpr fun j : Fin (finrank F A) =>
      eventually_all.mpr fun k : Fin (finrank F A) =>
        (algebraMap F (FiniteAdeles F) ((b).repr ((b) i * (b) j) k)).2
  · exact eventually_all.mpr fun i : Fin (finrank F A) =>
      eventually_all.mpr fun k : Fin (finrank F A) =>
        (algebraMap F (FiniteAdeles F) ((b).repr (regularTraceDualBasis b i) k)).2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A central simple algebra gives uniformly integral compact open levels whose good local
levels are the spherical subgroups in split matrix charts. -/
theorem exists_integralSplitLevels (hcen : Algebra.IsCentral F A) :
    ∃ (S : Finset P) (U : ∀ p : P, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
      (∀ p : P, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))) ∧
      IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup) ∧
      ∀ p ∉ S, ∃ (r : ℕ) (s : K p ⊗[F] A ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p)),
        U p = integralOpenSubgroup A p r s := by
  classical
  let : Algebra.IsCentral F A := hcen
  let B : CSA.{0, 0} F := { toAlgCat := AlgCat.of F A }
  have hbad₁ := Brauer.finite_nonsplitFinitePlaces B
  have hbad₂ := eventually_cofinite.mp (eventually_locallyIntegralBasis (F := F) (A := A))
  let S : Finset P := hbad₁.toFinset ∪ hbad₂.toFinset
  have hspl (p : P) (hp : p ∉ S) :
      ∃ r : ℕ, Nonempty (K p ⊗[F] A ≃ₐ[K p] Matrix (Fin (r + 1)) (Fin (r + 1)) (K p)) := by
    have hs : Brauer.IsSplit (Brauer.baseChange (K p) B) := by
      by_contra h
      exact hp (Finset.mem_union_left _ (hbad₁.mem_toFinset.mpr h))
    obtain ⟨n, hn, he⟩ := hs
    cases n with
    | zero => exact (Nat.not_lt_zero 0 hn).elim
    | succ r => exact ⟨r, he⟩
  have hgood (p : P) (hp : p ∉ S) : locallyIntegralBasis (A := A) p := by
    by_contra h
    exact hp (Finset.mem_union_right _ (hbad₂.mem_toFinset.mpr h))
  choose r hex using hspl
  let s (p : P) (hp : p ∉ S) := integralSplitChart b (O p) (hex p hp).some
  have hcompact (p : P) :
      ∃ V : OpenSubgroup (PlaceGroupPoints F G (.inr p)),
        IsCompact (V : Set (PlaceGroupPoints F G (.inr p))) := by
    obtain ⟨V, hV, -⟩ := exists_compactOpen_le (A := A) p ⊤
    exact ⟨V, hV⟩
  let U (p : P) :=
    if hp : p ∉ S then integralOpenSubgroup A p (r p hp) (s p hp) else (hcompact p).choose
  have hU (p : P) (hp : p ∉ S) : U p = integralOpenSubgroup A p (r p hp) (s p hp) := by
    simp only [U, dite_eq_left hp]
  refine ⟨S, U, ?_, ?_, fun p hp => ⟨r p hp, s p hp, hU p hp⟩⟩
  · intro p
    by_cases hp : p ∉ S
    · rw [hU p hp]
      exact isCompact_integralOpenSubgroup _ _ _ _
    · simpa only [U, dite_eq_right hp] using (hcompact p).choose_spec
  · apply FiniteAlgebraAdelicCoordinates.isUniformlyIntegral_of_coordinates b
    filter_upwards [S.eventually_cofinite_notMem] with p hp x hx
    change x ∈ U p at hx
    rw [hU p hp] at hx
    let e := matrixChart A p (r p hp) (s p hp)
    let y := FiniteAlgebraAdelicCoordinates.localUnits b p x
    change e x ∈ integralSubgroup (Fin (r p hp + 1)) (O p) at hx
    have he : e x = Units.mapEquiv (s p hp).toRingEquiv.toMulEquiv y := rfl
    rw [he, mem_integralSubgroup, ← map_inv] at hx
    change s p hp y.val ∈ (O p).matrix ∧ s p hp (y⁻¹).val ∈ (O p).matrix at hx
    exact ⟨(integralSplitChart_mem_iff b (O p) _ (hgood p hp).1 (hgood p hp).2 y.val).mp hx.1,
      (integralSplitChart_mem_iff b (O p) _ (hgood p hp).1 (hgood p hp).2 (y⁻¹).val).mp hx.2⟩

end Levels

section Spherical

open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.Unramified

variable (p : Langlands.Global.FinitePlace F) (r : ℕ)
  (s : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))

local instance : TopologicalSpace (FiniteLocalGL F (r + 1) p) := canonicalTopology F r p
local instance : IsTopologicalGroup (FiniteLocalGL F (r + 1) p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance : MeasurableSpace (FiniteLocalGL F (r + 1) p) := borel _
local instance : BorelSpace (FiniteLocalGL F (r + 1) p) := ⟨rfl⟩
local instance : (sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- The spherical Hecke corner on the split local points is commutative. -/
theorem integralSplitCorner_comm
    (f g : Hecke.HeckeAlgebra.Corner (localHaar A p r s) (integralOpenSubgroup A p r s)
      (isCompact_integralOpenSubgroup A p r s)) :
    f * g = g * f := by
  let W := CompletionPadic.padicField p
  let e := Hecke.cornerCoordinateEquiv (splitChart A p r s) (localHaar A p r s)
    (sphericalHaar W r) (integralOpenSubgroup A p r s) (sphericalOpenSubgroup W r)
    (isCompact_integralOpenSubgroup A p r s) (sphericalOpenSubgroup_isCompact W r)
    (fun x => (mem_integralOpenSubgroup_iff A p r s x).symm)
    (measurePreserving_splitChart A p r s)
  obtain ⟨x, rfl⟩ := e.surjective f
  obtain ⟨y, rfl⟩ := e.surjective g
  rw [← map_mul, ← map_mul, sphericalHeckeAlgebra_mul_comm W r]

end Spherical

end Langlands.Shimura.HarrisClozel.AllPlaces
