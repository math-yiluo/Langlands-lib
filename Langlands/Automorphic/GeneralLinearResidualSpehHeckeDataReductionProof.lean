import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataReductionStatement
import Langlands.Automorphic.LocalSphericalHecke
import Langlands.Representation.Unramified.HeckeComparisonProof
import Langlands.Representation.Unramified.ProductInducedSpectrum

/-! # Proof of the reduction of the Speh Hecke data to the local constituents

Proves `GeneralLinearResidualSpehHeckeDataReductionStatement`: the spherical Hecke character of
an irreducible summand of `L²([GL_{r+1}])` and the local constituents of the residual spectrum at
the unramified places give the spherical Hecke data of the Speh representations. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open RestrictionSplitCentre
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject sphericalSubgroup IsSubquotientOf)

/-- The canonical matrix topology on `GL_n(F_v)`, the one of the correspondence category
`AutomorphicObject (padicField v)`. -/
local instance spehReductionGeneralLinearTopology {F : Type} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

section Local

variable {F : Type} [Field F] [NumberField F] {p : Langlands.Global.FinitePlace F}

local instance spehReductionLocalTopology (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
local instance spehReductionLocalTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
local instance spehReductionLocalMeasurable (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
local instance spehReductionLocalBorel (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
local instance spehReductionLocalHaar (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If a spherical irreducible admissible representation `A` of `GL_{r+1}(F_p)` with spherical
Hecke spectrum `t` embeds into a subspace `W` of a representation `σ` on which the spherical Hecke
algebra acts by `χ`, then `χ` takes the standard scalar values of `t` on the standard Hecke
elements. -/
theorem standardHeckeElement_eq_of_intertwining
    (σ : Representation ℂ (FiniteLocalGL F (r + 1) p) V) (W : Submodule ℂ V)
    (χ : SphericalHeckeAlgebra (padicField p) r →ₐ[ℂ] ℂ)
    (hχ : HasSphericalHeckeCharacterOn σ W χ)
    (A : AutomorphicObject.{0, 0} (padicField p) r.succPNat) (t : Eigenvalues (r + 1))
    (ht : HasSphericalHeckeSpectrum (padicField p) A t)
    (f : A.obj.representation.IntertwiningMap σ) (hf : Function.Injective f.toLinearMap)
    (hfW : ∀ x, f.toLinearMap x ∈ W) (i : Fin (r + 2)) :
    χ (standardHeckeElement (padicField p) r i) = standardHeckeScalar (padicField p) t i := by
  obtain ⟨a, ha, ha0⟩ := Submodule.ne_bot_iff _ |>.mp ht.1
  let a' : Langlands.fixedVectors A.obj.representation (sphericalSubgroup (padicField p) r) :=
    ⟨a, ha⟩
  let T := Langlands.smoothLift A.obj.isSmooth f
  let y := Langlands.fixedVectorsMap T (sphericalSubgroup (padicField p) r) a'
  have hy0 : y ≠ 0 := by
    intro hy
    apply ha0
    apply hf
    rw [map_zero]
    exact congrArg (fun z => z.1.1) hy
  have hyW : y.1.1 ∈ W := hfW a
  have h1 := hχ.2 (standardHeckeElement (padicField p) r i) y hyW
  have h2 : smoothSphericalHeckeAction σ (standardHeckeElement (padicField p) r i) y =
      Langlands.fixedVectorsMap T (sphericalSubgroup (padicField p) r)
        (standardHeckeOperator (padicField p) A i a') :=
    (@Hecke.cornerAction_intertwiner (FiniteLocalGL F (r + 1) p) _
      ((padicField p).canonicalGeneralLinearTopology (r + 1))
      ((padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)) _ _ _ _ _ _ _ _
      (Unramified.sphericalHaar (padicField p) r) _
      A.obj.representation A.obj.isSmooth (Unramified.sphericalOpenSubgroup (padicField p) r)
      (Unramified.sphericalOpenSubgroup_isCompact (padicField p) r)
      (Langlands.smoothPart σ) (Langlands.isSmooth_smoothPart σ) T
      (standardHeckeElement (padicField p) r i) a').symm
  rw [ht.2 i a', map_smul] at h2
  exact smul_left_injective ℂ hy0 (h1.symm.trans h2)

end Local

/-- **Proof of `GeneralLinearResidualSpehHeckeDataReductionStatement`.** -/
theorem generalLinearResidualSpehHeckeDataReduction :
    GeneralLinearResidualSpehHeckeDataReductionStatement.{uV} := by
  classical
  intro hL hM F _ _ _ r G hG P hP hnc
  obtain ⟨m, d, hmd, S, Q, h, hm, hS, E, hE⟩ := hM F r P hP hnc
  let χ : Fin m → HeckeCharacter F := spehBlockCharacter F m
  let U : Finset (Langlands.Global.FinitePlace F) :=
    Q.exceptional ∪ E ∪
      Finset.univ.biUnion (fun j : Fin m => (χ j).finiteHeckeDeterminantTail (d + 1))
  have hU : Q.exceptional ⊆ U := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  refine ⟨m, d, S, Q.restrict hU, hm, ?_, hS, ?_⟩
  · rw [← hmd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro p hp
    have hpU : p ∉ U := hp
    have hpQ : p ∉ Q.exceptional := fun h' => hpU (hU h')
    have hpE : p ∉ E := fun h' =>
      hpU (Finset.mem_union_left _ (Finset.mem_union_right _ h'))
    have hpj : ∀ j : Fin m, p ∉ (Q.heckeDeterminantTwist (χ j)).exceptional := by
      intro j h'
      rw [CuspidalSpectralPresentation.heckeDeterminantTwist_exceptional] at h'
      rcases Finset.mem_union.mp h' with h' | h'
      · exact hpQ h'
      · exact hpU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h'⟩))
    obtain ⟨A, hAfix, hsub, f, hfinj, hfP⟩ := hE p hpE
    have hIA := fun j : Fin m =>
      Q.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents (χ j) h p
    let s : Fin m → Eigenvalues (d + 1) := fun j =>
      (Q.heckeDeterminantTwist (χ j)).spectralSystem.eigenvalues p (hpj j)
    have key : ∃ t : Eigenvalues (r + 1), HasSphericalSpectrum (padicField p) A t ∧
        (t : Multiset ℂˣ) = ∑ j, (s j : Multiset ℂˣ) := by
      refine ProductInducedSpectrum.exists_hasSphericalSpectrum_of_isSubquotientOf_productInduced
        (padicField p) r m (fun _ => d) hmd _ s ?_ A hAfix hsub
      intro j
      exact (sphericalHeckeComparison (padicField p) d _ (s j)).mpr
        ((Unramified.hasSphericalHeckeSpectrumClass_classOf _ _ _).mp
          ((((Q.heckeDeterminantTwist (χ j)).localComponent p).hasSphericalHeckeSpectrumClass_iff
            (hIA j).1 (hIA j).2 (s j)).mpr
            ((Q.heckeDeterminantTwist (χ j)).hasSpectrum p (hpj j))))
    obtain ⟨t, ht, hts⟩ := key
    have htH := (sphericalHeckeComparison (padicField p) r A t).mp ht
    obtain ⟨a, ha, ha0⟩ := Submodule.ne_bot_iff _ |>.mp hAfix
    obtain ⟨χP, hχP⟩ := hL F r p P hP
      ⟨f.toLinearMap a, hfP a, fun h0 => ha0 (hfinj (h0.trans (map_zero _).symm)),
        (Langlands.fixedVectorsMap f (sphericalSubgroup (padicField p) r) ⟨a, ha⟩).2⟩
    refine ⟨t, χP, ?_, hχP, fun i =>
      standardHeckeElement_eq_of_intertwining _ P χP hχP A t htH f hfinj hfP i⟩
    rw [hts]
    rfl

end Langlands.Automorphic.DiscreteHeckeIsolation
