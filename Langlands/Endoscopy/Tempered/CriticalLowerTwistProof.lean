import Langlands.Endoscopy.Tempered.CriticalLowerTwistStatement
import Langlands.Endoscopy.Tempered.CriticalSatakeProof
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness

/-! # Cuspidal determinant twists in lower-degree transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
open Filter
open scoped Classical
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Automorphic Langlands.Unramified

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum HeckeBlockTransfer HeckeDualBlocks

universe B

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
  {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F} {P : HeckeParameter X K C N}

private theorem exchange_of_charts
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (Chart P hv)) :
    Nonempty (Exchange P) := by
  let good (v : FinitePlace F) := ∃ hv : v ∉ X.U.bad, Nonempty (Chart P hv)
  let atGood (v : FinitePlace F) (h : good v) := h.choose_spec.some
  let σ (v : FinitePlace F) : Equiv.Perm (FinitePlacesAbove K v) :=
    if h : good v then (atGood v h).exchange else Equiv.refl _
  refine ⟨⟨σ, ?_, ?_⟩⟩
  · intro v w
    by_cases h : good v
    · simp only [σ, dite_eq_left h]
      exact (atGood v h).norm w
    · simp [σ, h]
  · intro m π
    filter_upwards [hc, X.U.bad.eventually_cofinite_notMem] with v hh hv w
    have h : good v := ⟨hv, hh hv⟩
    simp only [σ, dite_eq_left h]
    exact (atGood v h).labels w m π

/-- The standard polynomial family of any representative is independent of
the choice of lifts at the places where the dual charts exist. -/
theorem represents_of_charts
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (Chart P hv))
    (c : X.U.CA X.D) : ∃ p, Represents P c p := by
  obtain ⟨V, b, hb, he⟩ := c.property
  let p : Polys F K := fun v w => if hv : v ∉ V then
    (standard P (fun h => hv (b.good h)) w (b.value v hv).out).charpoly else 1
  refine ⟨p, V, ⟨b, hb⟩, Subtype.ext he, ?_⟩
  filter_upwards [hc] with v hh hv w x hx
  simp only [p, dite_eq_left hv]
  exact (hh (fun h => hv (b.good h))).some.invariant w _ x
    ((Quotient.out_eq (b.value v hv)).trans hx.symm)

variable [CompactSpace (AdeleQuotient K)]

private theorem relabeled_polynomial {m n : ℕ} (h : m = n) (a : ℂˣ) (t : Eigenvalues m)
    (M : Matrix (Fin n) (Fin n) ℂ) (hp : M.charpoly = satakeProduct 1 t) :
    satakeProduct 1 (Eigenvalues.scale a t) = scale a M.charpoly := by
  subst n
  rw [satakeProduct_scale 1 a t M hp, BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots
    a.ne_zero]
  rfl

/-- No uniform bound on the exceptional places of all cuspidal labels is
required. The polynomial comparison is made for one label at a time. -/
theorem UnitaryLabels.localize {R : HeckeRanks F K C} {L : HeckeLower R N}
    (A : UnitaryLabels P) (D : UnitaryLabels L.G.P) (χ : HeckeCharacter K)
    (hχ : ∀ m (π : C.Class m), (A.rep ⟨m, L.τ.map m π⟩).isoClass =
      ((D.rep ⟨m, π⟩).heckeDeterminantTwist χ).isoClass)
    (m : ℕ+) (π : C.Class m) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ w : FinitePlacesAbove K v,
      L.τ.map m π ∈ P.unramified w.val m ∧
      (cusp P w.val (L.τ.map m π)).charpoly =
        scale (χ.finiteUniformizerValue w.val) (cusp L.G.P w.val π).charpoly := by
  let a : Σ r, C.Class r := ⟨m, L.τ.map m π⟩
  let b : Σ r, C.Class r := ⟨m, π⟩
  let Q := (D.pres b).heckeDeterminantTwist χ
  have hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0,0}
      ((D.rep b).heckeDeterminantTwist χ).isoClass (A.pres a).spectralSystem :=
    ⟨_, A.pres a, hχ m π, rfl⟩
  have ht : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0,0}
      ((D.rep b).heckeDeterminantTwist χ).isoClass Q.spectralSystem := ⟨_, Q, rfl, rfl⟩
  have hu : ∀ᶠ w in cofinite, L.τ.map m π ∈ P.unramified w m ∧
      (cusp P w (L.τ.map m π)).charpoly =
        scale (χ.finiteUniformizerValue w) (cusp L.G.P w π).charpoly := by
    filter_upwards [A.polynomial a, D.polynomial b, (A.pres a).exceptional.eventually_cofinite_notMem,
      (D.pres b).exceptional.eventually_cofinite_notMem, Q.exceptional.eventually_cofinite_notMem]
      with w hA hD ha hb hQ
    refine ⟨(hA ha).1, (hA ha).2.trans ?_⟩
    rw [hs.eigenvalues_eq ht w ha hQ]
    exact relabeled_polynomial (Nat.sub_add_cancel m.pos) (χ.finiteUniformizerValue w)
      ((D.pres b).spectralSystem.eigenvalues w hb) _ (hD hb).2
  have hfin := eventually_cofinite.mp hu
  filter_upwards [SpectralSystem.eventually_avoidsAbove (F := F) hfin.toFinset] with v hv w
  have hw := hv w
  rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hw

theorem criticalLowerTwist : CriticalLowerTwistStatement := by
  intro F _ _ K _ _ _ _ C N X P hc
  refine ⟨exchange_of_charts hc, represents_of_charts hc, ?_⟩
  intro R L A D χ hχ
  let T (p : Polys F K) (hp : Represents L.G.P L.c p) : Twist P L :=
    ⟨p, hp, fun _ w => χ.finiteUniformizerValue w.val,
      fun m π => (A.localize (L := L) D χ hχ m π).mono fun _ h w _ => h w⟩
  refine ⟨fun p hp => ⟨T p hp, rfl, fun _ _ => rfl⟩, ?_⟩
  intro hl
  obtain ⟨p, hp⟩ := represents_of_charts hl L.c
  exact ⟨T p hp, fun _ _ => rfl⟩

end Langlands.Endoscopy.Tempered
