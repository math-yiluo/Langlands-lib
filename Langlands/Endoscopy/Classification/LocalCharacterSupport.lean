import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.Character.FiniteExpansion

/-! # Finite support of a local distribution character -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open HarmonicAnalysis Character Hecke CharacterSeparation SmoothRep
open private act separate no_fixed
  from Langlands.Representation.Character.FiniteExpansion
open scoped Classical
universe g r
variable {L : LocalGroup.{g}} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ L.X V} {h : IsAdmissible ρ} {s : Finset (L.Irr.{g,r})}

/-- A common zero of the finitely many characters is a zero of the given distribution. -/
def SupportedCharacter (L : LocalGroup.{g}) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ L.X V) (h : IsAdmissible ρ) (s : Finset (L.Irr.{g,r})) : Prop :=
  ∀ f : SchwartzBruhat L.X, (∀ c ∈ s, L.theta c f = 0) → distribution L.haar ρ h f = 0

/-- An irreducible subquotient outside the finite set would give a corner operator
which fixes a nonzero vector, yet has trace zero on every positive power. -/
theorem SupportedCharacter.detect (hs : L.SupportedCharacter ρ h s)
    (D : SmoothRep.{0,g,r} ℂ L.X) (hd : D.IsIrreducible)
    (hq : IsSubquotient D (SmoothRep.of ρ h.1)) :
    ∃ c ∈ s, Nonempty (D.representation.Equiv (L.model c).representation) := by
  by_contra hn
  have := nontrivial_of_isIrreducible hd
  obtain ⟨w, hw⟩ := exists_ne (0 : D)
  obtain ⟨J, hJ, hwJ, _⟩ := exists_compactOpen_fixed D.isSmooth D.isSmooth w w
  let v : fixedVectors D.representation J.toSubgroup := ⟨w, hwJ⟩
  have aux (t : Finset L.Irr.{g,r}) (ht : t ⊆ s) :
      ∃ a : HeckeAlgebra.Corner L.haar J hJ, act L.haar D J hJ a v = v ∧
        ∀ c ∈ t, act L.haar (L.model c) J hJ a = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by rw [map_one]; rfl, by simp⟩
    | @insert c t _ ih =>
      obtain ⟨hc, ht⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨a, ha, haz⟩ := ih ht
      obtain ⟨b, hb, hbz⟩ := separate L.haar hd (B := L.model c) c.val.exists_eq.choose_spec.1
        c.property (fun e => hn ⟨c, hc, e⟩) (v := v) hw hJ
      refine ⟨b * a, by rw [map_mul, Module.End.mul_apply, ha, hb], ?_⟩
      intro d hd'
      rcases Finset.mem_insert.mp hd' with rfl | hdt
      · rw [map_mul, hbz, zero_mul]
      · rw [map_mul, haz d hdt, mul_zero]
  obtain ⟨a, ha, haz⟩ := aux s (Finset.Subset.refl _)
  let A := SmoothRep.of ρ h.1
  have ha' : A.IsAdmissible := h
  have := ha'.2 J
  have hnil : IsNilpotent (act L.haar A J hJ a) := by
    apply RealReductive.isNilpotent_of_complex_power_traces
    intro m
    rw [← map_pow]
    refine (distribution_corner L.haar A.representation ha' J hJ _).symm.trans (hs _ ?_)
    intro c hc
    refine (distribution_corner L.haar (L.model c).representation c.property J hJ _).trans ?_
    change LinearMap.trace ℂ _ (act L.haar (L.model c) J hJ (a ^ (m + 1))) = 0
    rw [map_pow, haz c hc, zero_pow (Nat.succ_ne_zero _), map_zero]
  exact hw (congrArg Subtype.val (no_fixed L.haar hq a hnil v ha))

/-- One compact open subgroup detects all irreducible subquotients, so the
admissible representation has finite length. -/
theorem SupportedCharacter.length (hs : L.SupportedCharacter ρ h s) :
    (SmoothRep.of ρ h.1).HasFiniteLength := by
  have hvex : ∀ i : s, ∃ v : L.model i.val, v ≠ 0 := fun i => by
    have hi : (L.model i.val).IsIrreducible := i.val.val.exists_eq.choose_spec.1
    have := nontrivial_of_isIrreducible hi
    exact exists_ne 0
  choose v hv using hvex
  choose U hU using fun i => (L.model i.val).isSmooth (v i)
  obtain ⟨J, hJU, hJ, _⟩ := TestFunction.commonCompactOpenBiInvariance L.X ∅ (Finset.univ.inf U)
  let A := SmoothRep.of ρ h.1
  have : FiniteDimensional ℂ (fixedVectors A.representation J.toSubgroup) := h.2 J
  refine (compactOpenDetectionConsequences L.X A J hJ ?_).2.2.2
  intro D hd hq
  obtain ⟨c, hc, ⟨e⟩⟩ := hs.detect D hd hq
  let i : s := ⟨c, hc⟩
  have hJi : J ≤ U i := hJU.trans (Finset.inf_le (Finset.mem_univ i))
  have hj : v i ∈ fixedVectors (L.model c).representation J.toSubgroup :=
    fun k => hU i ⟨k, hJi k.property⟩
  exact ⟨e.symm (v i), map_mem_fixedVectors e.symm.toIntertwiningMap hj,
    fun h0 => hv i (e.symm.toLinearEquiv.map_eq_zero_iff.mp h0)⟩

theorem SupportedCharacter.finite (hs : L.SupportedCharacter ρ h s) :
    Module.Finite (MonoidAlgebra ℂ L.X) ρ.asModule := by
  have : IsNoetherian (MonoidAlgebra ℂ L.X) ρ.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hs.length).1
  infer_instance

end Langlands.Endoscopy.Classification.LocalGroup

namespace Langlands.Endoscopy.Classification.Points
open Character HarmonicAnalysis
universe u v w g r

/-- Any finite formal row computing the actual character gives such support,
including a row with complex weights. -/
theorem supported_of_realize {C : ECR.Catalog.{u,v,w}} (Y : Points.{u,v,w,g} C) (G : C.G)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Y.group G).X V}
    (h : IsAdmissible ρ) (b : LocalGroup.Irr.{g,r} (Y.group G) →₀ ℂ)
    (he : ∀ f, distribution (Y.group G).haar ρ h f = Y.spectrum.realize G b f) :
    (Y.group G).SupportedCharacter ρ h b.support := by
  intro f hf
  rw [he f]
  simp only [ECR.Spectrum.realize, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_eq_zero fun c hc => smul_eq_zero_of_right _ (hf c hc)

end Langlands.Endoscopy.Classification.Points
