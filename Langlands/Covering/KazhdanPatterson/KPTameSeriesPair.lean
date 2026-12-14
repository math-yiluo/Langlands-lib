import Langlands.Covering.KazhdanPatterson.KPTameTupleSeries
import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceInducingData
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence

/-! # Tame principal series pairs at the places of a spherical family -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits)
open CompletionPadic PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "E" => CompletionPadic.padicField v
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

private theorem tameDiagonal (a b : Fin (r + 1) → Fvˣ) :
    σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
  rw [kpFinitePlaceTwistedCocycle_apply]
  exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b

/-- The irreducible linear and genuine principal series at a tame place, matched
on diagonal powers by the given tuple. -/
def IsTameSeriesPair (z : Fin (r+1) → ℂˣ) (P : KPPrincipalSeriesCharacter σ D εv) : Prop :=
  letI := (D).topology
  (kpCompletionPrincipalSeries v (e v) z).IsIrreducible ∧
  IsKPTameTupleSeries E (e v) σ D Hv c (kpFinitePlace_rootsOfUnity_pow v) (C.tameDiagonal v) εv z P ∧
  (P.principalSeries hn).obj.IsIrreducible ∧ (P.principalSeries hn).obj.IsAdmissible ∧
  Module.finrank ℂ (fixedVectors (P.principalSeries hn).obj.representation (D).lift.range) = 1

variable (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)

include hgcd in
/-- An irreducible tuple in the linear field model yields a pair on the cover
in its twisted presentation. -/
theorem exists_tameSeriesPair (he : Continuous (e v) ∧ Continuous (e v).symm)
    (z : Fin (r+1) → ℂˣ) (hi : (kpCompletionPrincipalSeries v (e v) z).IsIrreducible) :
    ∃ P, C.IsTameSeriesPair v hv e z P := by
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (e v).symm.toRingHom
  have hs : Function.Surjective a := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (e v).toRingHom g, ?_⟩
    ext j k
    simp [a]
  have hir := (Clifford.isIrreducible_comp_iff_of_surjective a hs
    (principalSeriesOfTuple E z)).mp hi
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  obtain ⟨P, hP⟩ := exists_kpTameTupleSeries E (e v) he₁ he₂ σ D hn Hv c
    (kpFinitePlace_rootsOfUnity_pow v) (C.tameDiagonal v) εv
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (Or.inr rfl)
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (steinbergKPCocycle_eq_twist_zero _ _ _ _ _ _).symm (C.tameSplit_normalized v hv)
    (WeilHilbertSymbol.kpFinitePlace_residue_natCast_ne_zero v hv) hgcd z hir
  refine ⟨P, hi, ?_⟩
  exact hP

variable [CompactSpace (AdeleQuotient K)]

include hgcd in
/-- The pair may be chosen to realize the prescribed outside parameter and
the actual cuspidal local component simultaneously. -/
theorem exists_cuspidal_tameSeriesPair {V : Finset (Global.FinitePlace K)}
    (i : KPSphericalCuspidalFamily n r e V) (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm) :
    ∃ z : Fin (r+1) → ℂˣ, ∃ P, Eigenvalues.ofTuple z = i.parameters w ∧
      Monotone (fun j => ‖(z j : ℂ)‖) ∧ C.IsTameSeriesPair w.val hw e z P ∧
      IsCuspidalRealizationLocalComponent i.val.1 w.val
        ((kpCompletionPrincipalSeries w.val (e w.val) z).comp
          (Matrix.GeneralLinearGroup.map (e w.val).toRingHom)) := by
  obtain ⟨z, hz, hm, hi, hl⟩ := i.exists_principalSeries w
  obtain ⟨P, hp⟩ := C.exists_tameSeriesPair w.val hw e hgcd he z hi
  exact ⟨z, P, hz, hm, hp, hl⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
