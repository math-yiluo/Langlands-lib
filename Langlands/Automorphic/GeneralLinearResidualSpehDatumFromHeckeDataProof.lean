import Langlands.Automorphic.GeneralLinearResidualSpehDatumFromHeckeDataStatement
import Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionProof
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataReductionProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # Recovering the residual Speh datum from spherical Hecke data -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Unramified
open CompletionPadic (padicField)
open CuspidalPairFunctionalEquation (hasSphericalSpectrum_padicObject)

/-- The unramified Speh Hecke data determine the classes of every supplied datum
by comparing both summed spectra on the same form realization. -/
theorem generalLinearResidualSpehDatumFromHeckeData :
    GeneralLinearResidualSpehDatumFromHeckeDataStatement := by
  classical
  intro hSpeh F _ _ _ r P hP hnC Q j hj k n hn T T₀ h hQ
  obtain ⟨m, d, S, S₀, hm, _, hS, hχs⟩ := hSpeh F r P hP hnC
  obtain ⟨A, E, hsub, hsph, hemb⟩ := hQ
  let c (i : Fin k) : PositiveRankCuspidalClass F := ⟨n i, (T i).isoClass⟩
  let c' (u : Fin m) : PositiveRankCuspidalClass F :=
    ⟨d, (S.heckeDeterminantTwist (spehBlockCharacter F m u)).isoClass⟩
  let s (i : Fin k) : SpectralSystem (FinitePlace F) (c i).rank := (T₀ i).spectralSystem
  let t (u : Fin m) : SpectralSystem (FinitePlace F) (c' u).rank :=
    (S₀.heckeDeterminantTwist (spehBlockCharacter F m u)).spectralSystem
  have hc : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c i) (s i) := fun i =>
    ⟨T i, T₀ i, rfl, rfl⟩
  have hc' : ∀ u, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c' u) (t u) := fun u =>
    ⟨S.heckeDeterminantTwist (spehBlockCharacter F m u),
      S₀.heckeDeterminantTwist (spehBlockCharacter F m u), rfl, rfl⟩
  have hsame : (SpectralSystem.finiteSum s).SameEulerPolynomials (SpectralSystem.finiteSum t) := by
    filter_upwards [E.eventually_cofinite_notMem, S₀.exceptional.eventually_cofinite_notMem]
      with v hvE hvS
    intro hvs hvt
    have hvi : ∀ i, v ∉ (s i).exceptional := fun i => SpectralSystem.not_mem_exceptional s v hvs i
    have hvu : ∀ u, v ∉ (t u).exceptional := fun u => SpectralSystem.not_mem_exceptional t v hvt u
    obtain ⟨α, hα, hαs⟩ :=
      ProductInducedSpectrum.exists_hasSphericalSpectrum_of_isSubquotientOf_productInduced
        (padicField v) r k n hn
        (fun i => ((T₀ i).localComponent v).padicObject (h i v).1 (h i v).2)
        (fun i => (s i).eigenvalues v (hvi i))
        (fun i => hasSphericalSpectrum_padicObject (T₀ i) (h i) v (hvi i))
        (A v) (hsph v hvE) (hsub v)
    obtain ⟨f, hf⟩ := hemb v
    obtain ⟨f', hf', hfP⟩ := hj.exists_localIntertwining v f hf
    obtain ⟨β, χ, hβ, hχ, hχβ⟩ := hχs v hvS
    have hαβ : α = β := eq_of_standardHeckeScalar_eq (padicField v) fun u =>
      (standardHeckeElement_eq_of_intertwining _ P χ hχ (A v) α
        ((sphericalHeckeComparison (padicField v) r (A v) α).mp hα) f' hf' hfP u).symm.trans
        (hχβ u)
    have hβt : (β : Multiset ℂˣ) = ∑ u, ((t u).eigenvalues v (hvu u) : Multiset ℂˣ) := hβ
    have heq : (∑ i, ((s i).eigenvalues v (hvi i) : Multiset ℂˣ)) =
        ∑ u, ((t u).eigenvalues v (hvu u) : Multiset ℂˣ) := by
      calc
        _ = (α : Multiset ℂˣ) := hαs.symm
        _ = (β : Multiset ℂˣ) := congrArg Subtype.val hαβ
        _ = _ := hβt
    exact congrArg (fun z : Multiset ℂˣ =>
      (z.map (fun w : ℂˣ => 1 - Polynomial.C (w : ℂ) * Polynomial.X)).prod) heq
  obtain ⟨e, he⟩ := Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2
    F k m c c' s t hc hc' hsame
  refine ⟨m, d, S, hm, hS, ?_⟩
  change Finset.univ.val.map c = Finset.univ.val.map c'
  calc
    Finset.univ.val.map c = Finset.univ.val.map (c' ∘ e) :=
      congrArg (fun f => Finset.univ.val.map f) (funext he)
    _ = (Finset.univ.val.map e).map c' := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map c' := by rw [Multiset.map_univ_val_equiv]

end Langlands.Automorphic.DiscreteHeckeIsolation
