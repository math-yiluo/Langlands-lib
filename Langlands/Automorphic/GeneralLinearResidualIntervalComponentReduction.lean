import Langlands.Automorphic.GeneralLinearResidualIntervalComponentStatement
import Langlands.Automorphic.GeneralLinearConstituentHeckeEigenvector
import Langlands.Automorphic.GeneralLinearResidualSpehDatumFromHeckeDataProof
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # The Speh datum from an interval spectral component -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Unramified RestrictionSplitCentre
open Langlands.Global.GeneralLinearResidual
open CompletionPadic (padicField)

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- With a single interval, the translated interval multiset at the zero centre is the
multiset of the interval's base parameters. -/
theorem intervalEigenvalues_zero_coe_of_single {r : ℕ} (m d : Fin 1 → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) :
    ((intervalEigenvalues m d hsize a q 0 : Eigenvalues (r + 1)) : Multiset ℂˣ) =
      (Finset.univ : Finset (Fin (m 0 * d 0))).val.map (a 0) := by
  classical
  have hphase (i : Fin 1) :
      Units.mk0 (Complex.exp ((((-Real.log q * (0 : IntervalCentreSpace m d).val i : ℝ)) : ℂ) *
        Complex.I)) (Complex.exp_ne_zero _) = 1 := by
    ext
    simp
  change (Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map (fun j =>
      a j.1 j.2 * Units.mk0 (Complex.exp ((((-Real.log q *
        (0 : IntervalCentreSpace m d).val j.1 : ℝ)) : ℂ) * Complex.I)) (Complex.exp_ne_zero _)) = _
  simp only [hphase, mul_one]
  let e := Equiv.uniqueSigma (fun i : Fin 1 => Fin (m i * d i))
  calc
    (Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map (fun j => a j.1 j.2) =
        ((Finset.univ : Finset (Fin (m 0 * d 0))).val.map e.symm).map (fun j => a j.1 j.2) := by
      rw [Multiset.map_univ_val_equiv]
    _ = _ := by
      rw [Multiset.map_map]
      rfl

/-- The interval spectral components of `MW89` §II.3, in the Hecke form of
`GeneralLinearResidualIntervalComponentStatement`, give the Speh shape of the cuspidal datum of
every noncuspidal discrete summand. -/
theorem generalLinearResidualSpehDatum_of_intervalComponent
    (hComp : GeneralLinearResidualIntervalComponentStatement) :
    GeneralLinearResidualSpehDatumStatement := by
  classical
  intro F _ _ _ r P hP hnC Q j hj k n hn T T₀ h hQ
  obtain ⟨kc, mc, dc, hsize, S, Qc, dz, B, hHaar, hk, hm, hm1, hS, hB, hInv, hHecke⟩ :=
    hComp F r P hP hnC
  have := hHaar
  have : Infinite (Global.FinitePlace F) := numberField_finitePlaces_infinite F
  let ρ := canonicalL2RightAction F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
    centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))
  have hev := hj.eventually_hasStandardHeckeEigenvector T₀ h hQ
  have hcof := (Finset.univ.biUnion fun i => (Qc i).exceptional).eventually_cofinite_notMem
  have hsumEx :=
    (SpectralSystem.finiteSum (fun i => (T₀ i).spectralSystem)).exceptional.eventually_cofinite_notMem
  -- At a good place, the component forces one interval and identifies the zero-centre multiset.
  have hplace : ∀ v (hv1 : ∀ hv : v ∉ (SpectralSystem.finiteSum
        (fun i => (T₀ i).spectralSystem)).exceptional,
        ∃ α : Eigenvalues (r + 1), (α : Multiset ℂˣ) = ∑ i,
          ((T₀ i).spectralSystem.eigenvalues v
            (SpectralSystem.not_mem_exceptional (fun l => (T₀ l).spectralSystem) v hv i) :
            Multiset ℂˣ) ∧
          HasStandardHeckeEigenvector (canonicalL2LocalAction F r v) P α)
      (hv2 : v ∉ Finset.univ.biUnion fun i => (Qc i).exceptional)
      (hvs : v ∉ (SpectralSystem.finiteSum (fun i => (T₀ i).spectralSystem)).exceptional),
      ∃ (hp : ∀ i, v ∉ (Qc i).exceptional) (a : ∀ i, Fin (mc i * (dc i + 1)) → ℂˣ),
        (∀ i, ((Finset.univ : Finset (Fin (mc i * (dc i + 1)))).val.map (a i) : Multiset ℂˣ) =
          ∑ u : Fin (mc i), (Eigenvalues.scale
            ((HeckeCharacter.normPower F
              (((mc i : ℂ) + 1) / 2 - ((u : ℕ) + 1 : ℂ))).finiteUniformizerValue v)
            ((Qc i).spectralSystem.eigenvalues v (hp i)) : Multiset ℂˣ)) ∧
        kc = 1 ∧ ∃ α : Eigenvalues (r + 1),
          (α : Multiset ℂˣ) = ∑ i, ((T₀ i).spectralSystem.eigenvalues v
            (SpectralSystem.not_mem_exceptional (fun l => (T₀ l).spectralSystem) v hvs i) :
            Multiset ℂˣ) ∧
          intervalEigenvalues mc (fun i => dc i + 1) hsize a
            ((padicField v).canonicalTopologicalData.residueCardinality : ℝ) 0 = α := by
    intro v hv1 hv2 hvs
    have hp : ∀ i, v ∉ (Qc i).exceptional := fun i hi =>
      hv2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨α, hα, x, hxP, hx0, hxe⟩ := hv1 hvs
    obtain ⟨a, ha, haEig⟩ := hHecke v hp
    have hq : (1 : ℝ) < ((padicField v).canonicalTopologicalData.residueCardinality : ℝ) := by
      exact_mod_cast (padicField v).canonicalTopologicalData.residueCardinality_gt_one
    have hxne : x.val.val ≠ 0 := by
      intro h0
      exact hx0 (Submodule.coe_eq_zero.mp (Submodule.coe_eq_zero.mp h0))
    obtain ⟨hk1, h0⟩ := intervalSpectralComponent_eq_one_of_hecke ρ hP (padicField v) mc
      (fun i => dc i + 1) hsize hk hm (fun i => Nat.succ_pos _) a hq dz α B hInv hB hxP hxne
      (haEig x α hxP hxe)
    exact ⟨hp, a, ha, hk1, α, hα, h0⟩
  obtain ⟨v₀, hv₀⟩ := (hev.and (hcof.and hsumEx)).exists
  obtain ⟨_, _, _, hk1, _⟩ := hplace v₀ hv₀.1 hv₀.2.1 hv₀.2.2
  subst hk1
  have hm0 : 1 < mc 0 := by simpa using hm1
  let c (i : Fin k) : PositiveRankCuspidalClass F := ⟨n i, (T i).isoClass⟩
  let c' (u : Fin (mc 0)) : PositiveRankCuspidalClass F :=
    ⟨dc 0, ((S 0).heckeDeterminantTwist (spehBlockCharacter F (mc 0) u)).isoClass⟩
  let s (i : Fin k) : SpectralSystem (Global.FinitePlace F) (c i).rank := (T₀ i).spectralSystem
  let t (u : Fin (mc 0)) : SpectralSystem (Global.FinitePlace F) (c' u).rank :=
    ((Qc 0).heckeDeterminantTwist (spehBlockCharacter F (mc 0) u)).spectralSystem
  have hc : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c i) (s i) := fun i =>
    ⟨T i, T₀ i, rfl, rfl⟩
  have hc' : ∀ u, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c' u) (t u) := fun u =>
    ⟨(S 0).heckeDeterminantTwist (spehBlockCharacter F (mc 0) u),
      (Qc 0).heckeDeterminantTwist (spehBlockCharacter F (mc 0) u), rfl, rfl⟩
  have hsame : (SpectralSystem.finiteSum s).SameEulerPolynomials (SpectralSystem.finiteSum t) := by
    filter_upwards [hev, hcof] with v hv1 hv2
    intro hvs hvt
    have hvu : ∀ u, v ∉ (t u).exceptional := fun u => SpectralSystem.not_mem_exceptional t v hvt u
    obtain ⟨hp, a, ha, _, α, hα, h0⟩ := hplace v hv1 hv2 hvs
    have heq : (∑ i, ((s i).eigenvalues v
          (SpectralSystem.not_mem_exceptional s v hvs i) : Multiset ℂˣ)) =
        ∑ u, ((t u).eigenvalues v (hvu u) : Multiset ℂˣ) := by
      calc
        _ = (α : Multiset ℂˣ) := hα.symm
        _ = ((intervalEigenvalues mc (fun i => dc i + 1) hsize a
              ((padicField v).canonicalTopologicalData.residueCardinality : ℝ) 0 :
              Eigenvalues (r + 1)) : Multiset ℂˣ) := by rw [h0]
        _ = (Finset.univ : Finset (Fin (mc 0 * (dc 0 + 1)))).val.map (a 0) :=
          intervalEigenvalues_zero_coe_of_single mc (fun i => dc i + 1) hsize a _
        _ = _ := ha 0
    exact congrArg (fun z : Multiset ℂˣ =>
      (z.map (fun w : ℂˣ => 1 - Polynomial.C (w : ℂ) * Polynomial.X)).prod) heq
  obtain ⟨e, he⟩ := Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2
    F k (mc 0) c c' s t hc hc' hsame
  refine ⟨mc 0, dc 0, S 0, hm0, hS 0, ?_⟩
  change Finset.univ.val.map c = Finset.univ.val.map c'
  calc
    Finset.univ.val.map c = Finset.univ.val.map (c' ∘ e) :=
      congrArg (fun f => Finset.univ.val.map f) (funext he)
    _ = (Finset.univ.val.map e).map c' := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map c' := by rw [Multiset.map_univ_val_equiv]

end Langlands.Automorphic.DiscreteHeckeIsolation
