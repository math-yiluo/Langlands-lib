import Langlands.Algebra.AffineJet.Truncation
import Langlands.AlgebraicGeometry.AffineArc
import Langlands.AlgebraicGeometry.JetProjectionProof
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-! # Independence of the level for locally closed affine cylinders -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry (schemeCodim)

universe u v

namespace Langlands.AffineJet

private lemma locallyClosed_subset {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {S T : Set X} (hS : IsLocallyClosed S) (hT : IsLocallyClosed T)
    (h : ∀ x ∈ closedPoints X, x ∈ S → x ∈ T) : S ⊆ T := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hT
  intro x hx
  constructor
  · by_contra hxU
    obtain ⟨y, ⟨hy, hyU⟩, hyc⟩ := nonempty_inter_closedPoints (Z := S ∩ Uᶜ)
      ⟨x, hx, hxU⟩ (hS.inter hU.isClosed_compl.isLocallyClosed)
    exact hyU (h y hyc hy).1
  · by_contra hxZ
    obtain ⟨y, ⟨hy, hyZ⟩, hyc⟩ := nonempty_inter_closedPoints (Z := S ∩ Zᶜ)
      ⟨x, hx, hxZ⟩ (hS.inter hZ.isOpen_compl.isLocallyClosed)
    exact hyZ (h y hyc hy).2

variable {k : Type u} {J : Type v} [Field k] {M N : ℕ} {S : Set (J → PowerSeries k)}

private lemma closedPoint_eq_point [IsAlgClosed k] [Finite J]
    (x : space k J N) (hx : x ∈ closedPoints (space k J N)) :
    ∃ z : J × Fin N → k, x = point (RingHom.id k) z := by
  let p : PrimeSpectrum (MvPolynomial (J × Fin N) k) := x
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hx)
  refine ⟨z, PrimeSpectrum.ext ?_⟩
  change p.asIdeal = RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k) z)
  rw [hz]
  exact Ideal.ext fun f => MvPolynomial.mem_vanishingIdeal_singleton_iff z f

/-- Lift the input jet by zero and truncate to level `M`. This polynomial map also
works when `M` is smaller than the input level. -/
private lemma exists_lift_map (k J : Type*) [Field k] (N M : ℕ) :
    ∃ f : space k J N ⟶ space k J M, ∀ z : J × Fin N → k,
      f (point (RingHom.id k) z) = point (RingHom.id k) (truncate M (lift z)) := by
  let vars : J × Fin M → MvPolynomial (J × Fin N) k := fun ji =>
    if h : ji.2.val < N then MvPolynomial.X (ji.1, ⟨ji.2.val, h⟩) else 0
  let e := MvPolynomial.eval₂Hom (MvPolynomial.C (R := k)) vars
  refine ⟨Spec.map (CommRingCat.ofHom e), fun z => PrimeSpectrum.ext ?_⟩
  change RingHom.ker ((MvPolynomial.eval₂Hom (RingHom.id k) z).comp e) =
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k) (truncate M (lift z)))
  apply congrArg RingHom.ker
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
  · intro ji
    simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', vars, truncate, lift,
      PowerSeries.coeff_mk]
    split
    · exact MvPolynomial.eval₂Hom_X' _ _ _
    · exact map_zero _

private lemma realizes_lift
    {Z : Set (space k J M)} (hZ : Realizes S Z) (ha : Admissible N S) :
    ∃ W : Set (space k J N), Realizes S W := by
  obtain ⟨f, hf⟩ := exists_lift_map k J N M
  refine ⟨f ⁻¹' Z, ha, hZ.2.1.preimage f.continuous, fun x => ?_⟩
  rw [Set.mem_preimage, hf, ← hZ.2.2, show S = truncate N ⁻¹' (truncate N '' S) from ha,
    Set.mem_preimage, Set.mem_preimage, truncate_lift]

variable [IsAlgClosed k] [Finite J]

private lemma realizes_unique
    {Z W : Set (space k J N)} (hZ : Realizes S Z) (hW : Realizes S W) : Z = W := by
  let : JacobsonSpace (space k J N) :=
    inferInstanceAs (JacobsonSpace (PrimeSpectrum (MvPolynomial (J × Fin N) k)))
  have h : ∀ x ∈ closedPoints (space k J N), x ∈ Z ↔ x ∈ W := by
    intro x hx
    obtain ⟨z, rfl⟩ := closedPoint_eq_point x hx
    have hz := (hZ.2.2 (lift z)).symm.trans (hW.2.2 (lift z))
    rwa [truncate_lift] at hz
  exact Set.Subset.antisymm
    (locallyClosed_subset hZ.2.1 hW.2.1 fun x hx => (h x hx).mp)
    (locallyClosed_subset hW.2.1 hZ.2.1 fun x hx => (h x hx).mpr)

private lemma realizes_iff_preimage {Z : Set (space k J M)} (hZ : Realizes S Z)
    (h : M ≤ N) (W : Set (space k J N)) : Realizes S W ↔ W = projection k J h ⁻¹' Z := by
  have hP : Realizes S (projection k J h ⁻¹' Z) := by
    refine ⟨hZ.1.mono h, hZ.2.1.preimage (projection k J h).continuous, fun x => ?_⟩
    rw [Set.mem_preimage, (jetProjection k J M N h).2.1 k (RingHom.id k), project_truncate]
    exact hZ.2.2 x
  exact ⟨fun hW => realizes_unique hW hP, fun e => e.symm ▸ hP⟩

private lemma codim_eq
    {Z : Set (space k J M)} {W : Set (space k J N)} (hZ : Realizes S Z) (hW : Realizes S W) :
    schemeCodim Z = schemeCodim W := by
  rcases le_total M N with h | h
  · rw [(realizes_iff_preimage hZ h W).mp hW, (jetProjection.{u,v,u} k J M N h).2.2]
  · rw [(realizes_iff_preimage hW h Z).mp hZ, (jetProjection.{u,v,u} k J N M h).2.2]

/-- The codimension and the locally closed loci of a cylinder are independent of
its presentation at a positive admissible level. -/
theorem levelIndependence : LevelIndependenceStatement.{u,v} := by
  intro k J _ _ _ S M hM Z hZ
  refine ⟨le_antisymm ?_ ?_, ?_, fun _ h => realizes_iff_preimage hZ h⟩
  · exact iInf_le_of_le M <| iInf_le_of_le hM <| iInf_le_of_le Z <| iInf_le _ hZ
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun hW =>
      (codim_eq hZ hW).le
  · intro N _ ha
    obtain ⟨W, hW⟩ := realizes_lift hZ ha
    exact ⟨W, hW, fun _ hV => realizes_unique hV hW⟩

end Langlands.AffineJet
