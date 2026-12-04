import Langlands.Representation.Aubert.General.LengthTwoExtraction
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Filtration.ExactFamilyLengthProof
import Langlands.Representation.Smooth.LengthTwoEndpoints

/-! # Ordered constituents from a two-piece Jacquet module -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.Aubert.General

open SmoothRep

universe uG uM uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [Group M] [TopologicalSpace M]
  (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uM, uV} ℂ M)
  (Ind : SmoothRep.{0, uM, uV} ℂ M ⥤ SmoothRep.{0, uG, uV} ℂ G)

/-- Suppose the Jacquet module of `Ind σ` has the two nonisomorphic simple constituents
`σ` and `τ`, and the exact Jacquet functor detects all irreducible subquotients of `Ind σ`.
If `Ind σ` is reducible, its actual subrepresentation and quotient have Jacquet modules
`σ` and `τ` respectively. The quotient embeds properly in `Ind τ` if the latter also has
Jacquet length two. -/
theorem orderedTwoConstituentSequence_of_Jacquet
    (adj : J ⊣ Ind) [Ind.PreservesZeroMorphisms]
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    (σ τ : SmoothRep.{0, uM, uV} ℂ M) (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    (hne : ¬ Nonempty (σ ≅ τ))
    (i : τ ⟶ J.obj (Ind.obj σ)) (p : J.obj (Ind.obj σ) ⟶ σ)
    (hgeom : IsShortExact (hom i) (hom p))
    (hdetect : ∀ X : SmoothRep.{0, uG, uV} ℂ G,
      X.IsIrreducible → IsSubquotient X (Ind.obj σ) → Nontrivial (J.obj X))
    (hred : ¬ (Ind.obj σ).IsIrreducible)
    (hrev : repLength (J.obj (Ind.obj τ)).representation = 2) :
    ∃ (S Q : SmoothRep.{0, uG, uV} ℂ G) (f : S ⟶ Ind.obj σ) (q : Ind.obj σ ⟶ Q),
      S.IsIrreducible ∧ Q.IsIrreducible ∧ IsShortExact (hom f) (hom q) ∧
      Nonempty (J.obj S ≅ σ) ∧ Nonempty (J.obj Q ≅ τ) ∧
      ∃ j : Q ⟶ Ind.obj τ, Function.Injective (hom j) ∧ ¬ Function.Surjective (hom j) := by
  let P := Ind.obj σ
  have hJP : repLength (J.obj P).representation = 2 := by
    rw [repLength_eq_add_of_exact (hom i) (hom p) hgeom.1 hgeom.2.1 hgeom.2.2,
      repLength_eq_one_iff.mpr hτ, repLength_eq_one_iff.mpr hσ]
    norm_num
  have hP : repLength P.representation ≤ 2 := by
    have hb := exactFamilyLengthBound Unit G (fun _ => M) (fun _ => J) (fun _ => hJ)
      P (fun _ => 2) (fun _ => hJP.le) (fun X hX hXP => ⟨(), hdetect X hX hXP⟩)
    obtain ⟨s, hs, f, hf⟩ : HasCompositionLengthAtMost P.obj 2 := by simpa using hb
    change repLength P.obj.ρ ≤ 2
    rw [repLength_eq_of_hasSimpleFactors f hf]
    exact_mod_cast hs
  have hnt : Nontrivial (J.obj P) := repLength_pos_iff.mp (by rw [hJP]; norm_num)
  let : Nontrivial P := by
    by_contra hn
    let : Subsingleton P := not_nontrivial_iff_subsingleton.mp hn
    exact (not_subsingleton_iff_nontrivial.mpr hnt)
      (RepresentedParabolic.subsingleton_obj_of_subsingleton hJ P)
  obtain ⟨S, Q, hS, hQ, f, q, hex⟩ :=
    exists_two_irreducible_factors_of_length_le_two P hP hred
  let f' := ofHom f
  let q' := ofHom q
  have hs := hJ S.val P Q.val f' q' hex.1 hex.2.1 hex.2.2
  have hNS := hdetect S.val hS (IsSubrepresentation.isSubquotient ⟨f', hex.1⟩)
  have hNQ := hdetect Q.val hQ (IsQuotient.isSubquotient ⟨q', hex.2.1⟩)
  have hends := endpoints_iso_of_shortExact_two_irreducibles
    (f := hom (J.map f')) (g := hom (J.map q')) ⟨hs.1, hs.2.2, hs.2.1⟩
    hgeom hτ hσ hNS hNQ
  have hAdjZero (X : SmoothRep.{0, uG, uV} ℂ G) (Y : SmoothRep.{0, uM, uV} ℂ M) :
      adj.homEquiv X Y 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  let : Nontrivial S.val := repLength_pos_iff.mp (by rw [repLength_eq_one_iff.mpr hS]; norm_num)
  have hf0 : f' ≠ 0 := by
    intro h
    apply LinearMap.ne_zero_of_injective hex.1
    exact congrArg (fun g => (hom g).toLinearMap) h
  let g := (adj.homEquiv S.val σ).symm f'
  have hg0 : hom g ≠ 0 := by
    intro h
    have h' : g = 0 := congrArg (fun v => ofHom v) h
    apply hf0
    calc
      f' = adj.homEquiv S.val σ g := ((adj.homEquiv S.val σ).apply_symm_apply f').symm
      _ = 0 := h' ▸ hAdjZero S.val σ
  obtain ⟨eS, eQ⟩ : Nonempty (J.obj S.val ≅ σ) ∧ Nonempty (J.obj Q.val ≅ τ) := by
    rcases hends with ⟨⟨e⟩, _⟩ | hordered
    · exfalso
      let : (J.obj S.val).representation.IsIrreducible := isIrreducible_of_iso e.symm hτ
      let : σ.representation.IsIrreducible := hσ
      have hinj := (Representation.IsIrreducible.injective_or_eq_zero (hom g)).resolve_right hg0
      have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero (hom g)).resolve_right hg0
      exact hne ⟨(mkIso ((hom g).ofBijective ⟨hinj, hsurj⟩)).symm ≪≫ e⟩
    · exact hordered
  let e := Classical.choice eQ
  let j := adj.homEquiv Q.val τ e.hom
  let : Nontrivial (J.obj Q.val) := hNQ
  have hj0 : hom j ≠ 0 := by
    intro h
    have hj : j = 0 := congrArg (fun v => ofHom v) h
    have he : e.hom = 0 := (adj.homEquiv Q.val τ).injective ((show adj.homEquiv Q.val τ e.hom = 0 from hj).trans
      (hAdjZero Q.val τ).symm)
    apply LinearMap.ne_zero_of_injective (equivOfIso e).injective
    exact congrArg (fun v => (hom v).toLinearMap) he
  let : Q.val.representation.IsIrreducible := hQ
  have hji := (Representation.IsIrreducible.injective_or_eq_zero (hom j)).resolve_right hj0
  refine ⟨S.val, Q.val, f', q', hS, hQ, hex, eS, eQ, j, hji, ?_⟩
  intro hjs
  let ej := mkIso ((hom j).ofBijective ⟨hji, hjs⟩)
  have hlen := repLength_congr (equivOfIso (e.symm ≪≫ J.mapIso ej))
  rw [hrev, repLength_eq_one_iff.mpr hτ] at hlen
  norm_num at hlen

end Langlands.Aubert.General
