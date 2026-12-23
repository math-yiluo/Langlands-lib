import Langlands.Representation.Aubert.General.LengthTwoExtraction
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor
import Langlands.Representation.Category.Abelian

/-! # Comparing finite-length images by their lengths on irreducibles -/

noncomputable section
open CategoryTheory
universe uG uH uV uW

namespace Langlands.SmoothRep

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]
  {F D : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uH,uW} ℂ H}

private theorem imageLength_zero (hF : PreservesFiniteLengthShortExact F)
    (X : SmoothRep.{0,uG,uV} ℂ G) (hX : X.HasFiniteLength) [Subsingleton X] :
    repLength (F.obj X).representation = 0 := by
  have hs : IsShortExact (hom (𝟙 X)) (hom (𝟙 X)) :=
    ⟨Function.injective_id, Function.surjective_id, Subsingleton.elim _ _⟩
  have he := (hF (𝟙 X) (𝟙 X) hX hX hX hs).2.2
  rw [F.map_id] at he
  apply repLength_eq_zero_iff.mpr
  refine ⟨fun x y => ?_⟩
  have hz (z : F.obj X) : z = 0 := by
    have h : z ∈ LinearMap.ker (hom (𝟙 (F.obj X))).toLinearMap := by
      rw [← he]
      exact ⟨z, rfl⟩
    exact LinearMap.mem_ker.mp h
  exact (hz x).trans (hz y).symm

private theorem imageLength_add (hF : PreservesFiniteLengthShortExact F)
    (X : SmoothRep.{0,uG,uV} ℂ G) (hX : X.HasFiniteLength)
    (S : Subrepresentation X.representation)
    (hS : (X.subrepresentation S).HasFiniteLength) (hQ : (X.quotient S).HasFiniteLength) :
    repLength (F.obj X).representation = repLength (F.obj (X.subrepresentation S)).representation +
      repLength (F.obj (X.quotient S)).representation := by
  have he := hF (X.subtype S) (X.mkQ S) hS hX hQ (subrepresentation_quotient_shortExact X S)
  exact repLength_eq_add_of_exact _ _ he.1 he.2.1 he.2.2

/-- Two functors exact on finite-length objects have equal image lengths there if
    they give the same length on each irreducible. -/
theorem imageLength_eq_of_irreducibles (hF : PreservesFiniteLengthShortExact F)
    (hD : PreservesFiniteLengthShortExact D)
    (hs : ∀ X : SmoothRep.{0,uG,uV} ℂ G, X.IsIrreducible →
      repLength (F.obj X).representation = repLength (D.obj X).representation)
    (X : SmoothRep.{0,uG,uV} ℂ G) (hX : X.HasFiniteLength) :
    repLength (F.obj X).representation = repLength (D.obj X).representation := by
  induction hn : repLength X.representation using WellFoundedLT.induction generalizing X with
  | ind n ih =>
    cases subsingleton_or_nontrivial X with
    | inl hz => rw [imageLength_zero hF X hX, imageLength_zero hD X hX]
    | inr hne =>
      by_cases h : X.IsIrreducible
      · exact hs X h
      obtain ⟨S, h0, h1⟩ := exists_proper_subrepresentation_of_not_irreducible X h
      have ha : 0 < repLength (X.subrepresentation S).representation :=
        repLength_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
          (show S.toSubmodule ≠ ⊥ from fun e => h0 (Subrepresentation.toSubmodule_injective e)))
      have hb : 0 < repLength (X.quotient S).representation :=
        repLength_pos_iff.mpr (Submodule.Quotient.nontrivial_iff.mpr
          (show S.toSubmodule ≠ ⊤ from fun e => h1 (Subrepresentation.toSubmodule_injective e)))
      have he := subrepresentation_quotient_shortExact X S
      have hn' := hn.symm.trans (repLength_eq_add_of_exact _ _ he.1 he.2.1 he.2.2)
      have hlt : n < ⊤ := hn ▸ lt_top_iff_ne_top.mpr
        (show repLength X.representation ≠ ⊤ from Module.length_ne_top_iff.mpr hX)
      rw [hn'] at hlt
      obtain ⟨hS, hQ⟩ := ENat.add_lt_top.mp hlt
      have hSf : (X.subrepresentation S).HasFiniteLength := Module.length_ne_top_iff.mp hS.ne
      have hQf : (X.quotient S).HasFiniteLength := Module.length_ne_top_iff.mp hQ.ne
      have hslt : repLength (X.subrepresentation S).representation < n := by
        rw [hn']
        simpa only [add_zero] using (ENat.add_lt_add_iff_left hS.ne).mpr hb
      have hqlt : repLength (X.quotient S).representation < n := by
        rw [hn']
        simpa only [zero_add] using (ENat.add_lt_add_iff_right hQ.ne).mpr ha
      rw [imageLength_add hF X hX S hSf hQf, imageLength_add hD X hX S hSf hQf,
        ih _ hslt (X.subrepresentation S) hSf rfl, ih _ hqlt (X.quotient S) hQf rfl]

/-- A surjective comparison at a finite-length object is invertible if the target
    has finite length and the functors agree in length on irreducibles. -/
def isoOfLengthComparison (hF : PreservesFiniteLengthShortExact F)
    (hD : PreservesFiniteLengthShortExact D)
    (hs : ∀ X : SmoothRep.{0,uG,uV} ℂ G, X.IsIrreducible →
      repLength (F.obj X).representation = repLength (D.obj X).representation)
    (X : SmoothRep.{0,uG,uV} ℂ G) (hX : X.HasFiniteLength) (hY : (D.obj X).HasFiniteLength)
    (f : F.obj X ⟶ D.obj X) (hf : Function.Surjective (hom f)) : F.obj X ≅ D.obj X := by
  let S := (hom f).ker
  let j := (F.obj X).subtype S
  have he : LinearMap.range (hom j).toLinearMap = LinearMap.ker (hom f).toLinearMap :=
    Submodule.range_subtype _
  have hadd := repLength_eq_add_of_exact (hom j) (hom f) (subtype_injective _ _) hf he
  have hz : repLength S.toRepresentation = 0 := by
    have hfin : repLength (D.obj X).representation ≠ ⊤ := Module.length_ne_top_iff.mpr hY
    apply ENat.add_right_injective_of_ne_top hfin
    dsimp only
    rw [add_comm, add_zero]
    exact hadd.symm.trans (imageLength_eq_of_irreducibles hF hD hs X hX)
  have hzero := repLength_eq_zero_iff.mp hz
  have hinj : Function.Injective (hom f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact congrArg Subtype.val (hzero.elim (⟨x, hx⟩ : S.toSubmodule) 0)
  have : Mono f := (mono_iff_injective f).mpr hinj
  have : Epi f := (epi_iff_surjective f).mpr hf
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

@[simp] theorem isoOfLengthComparison_hom (hF : PreservesFiniteLengthShortExact F)
    (hD : PreservesFiniteLengthShortExact D)
    (hs : ∀ X : SmoothRep.{0,uG,uV} ℂ G, X.IsIrreducible →
      repLength (F.obj X).representation = repLength (D.obj X).representation)
    (X : SmoothRep.{0,uG,uV} ℂ G) (hX : X.HasFiniteLength) (hY : (D.obj X).HasFiniteLength)
    (f : F.obj X ⟶ D.obj X) (hf : Function.Surjective (hom f)) :
    (isoOfLengthComparison hF hD hs X hX hY f hf).hom = f := rfl

end Langlands.SmoothRep
