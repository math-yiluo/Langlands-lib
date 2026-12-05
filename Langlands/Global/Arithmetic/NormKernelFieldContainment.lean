import Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.AdelicFunctoriality.AlmostEverywhereSplitNormProof
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.ClassFieldTheory.Global.Artin.ArtinUniqueness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# Field containment detected by a cyclic norm-kernel character

If a cyclic norm-kernel character of a number field vanishes on the norms from
a second field, the cyclic field embeds into the second field over the base.
-/

noncomputable section

universe u

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global.Artin
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Global

variable {K E M : Type u} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [Field M] [NumberField M] [Algebra K M] [Algebra E M] [IsScalarTower K E M]

omit [NumberField K] [NumberField E] [NumberField M] in
private theorem liesOver_under_of_liesOver (p : FinitePlace K) (w : FinitePlace M)
    [w.asIdeal.LiesOver p.asIdeal] :
    (w.under (𝓞 E)).asIdeal.LiesOver p.asIdeal := by
  constructor
  change p.asIdeal = (w.asIdeal.under (𝓞 E)).under (𝓞 K)
  rw [Ideal.under_under]
  exact Ideal.LiesOver.over

private theorem isArithFrobAt_under (p : FinitePlace K) (w : FinitePlace M)
    [w.asIdeal.LiesOver p.asIdeal] (g : M ≃ₐ[K] M) (s : E ≃ₐ[K] E)
    (hs : ∀ x : E, g (algebraMap E M x) = algebraMap E M (s x))
    (hg : (RingOfIntegers.mapAlgHom g).IsArithFrobAt w.asIdeal) :
    (RingOfIntegers.mapAlgHom s).IsArithFrobAt (w.under (𝓞 E)).asIdeal := by
  let t := w.under (𝓞 E)
  let := liesOver_under_of_liesOver (E := E) p w
  intro x
  change RingOfIntegers.mapAlgHom s x - x ^ Nat.card (𝓞 K ⧸ t.asIdeal.under (𝓞 K)) ∈
    w.asIdeal.under (𝓞 E)
  rw [← t.asIdeal.over_def p.asIdeal]
  change algebraMap (𝓞 E) (𝓞 M) (_ - _) ∈ w.asIdeal
  rw [map_sub, map_pow]
  have hmap : RingOfIntegers.mapAlgHom g (algebraMap (𝓞 E) (𝓞 M) x) =
      algebraMap (𝓞 E) (𝓞 M) (RingOfIntegers.mapAlgHom s x) := Subtype.ext (hs x)
  rw [← hmap, w.asIdeal.over_def p.asIdeal]
  exact hg _

omit [NumberField M] [Algebra K M] [Algebra E M] [IsScalarTower K E M] in
private theorem inertiaDeg_eq_one_iff_identity_frob (p : FinitePlace K) (t : FinitePlace E)
    [t.asIdeal.LiesOver p.asIdeal] :
    t.asIdeal.inertiaDeg (𝓞 K) = 1 ↔
      (RingOfIntegers.mapAlgHom (1 : E ≃ₐ[K] E)).IsArithFrobAt t.asIdeal := by
  classical
  let : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  let : Field (𝓞 E ⧸ t.asIdeal) := Ideal.Quotient.field _
  let : Fintype (𝓞 K ⧸ p.asIdeal) := Fintype.ofFinite _
  let frob := FiniteField.frobeniusAlgHom (𝓞 K ⧸ p.asIdeal) (𝓞 E ⧸ t.asIdeal)
  have horder : t.asIdeal.inertiaDeg (𝓞 K) = orderOf frob := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal t.asIdeal, ← FiniteField.orderOf_frobeniusAlgHom]
  rw [horder, orderOf_eq_one_iff]
  constructor
  · intro h x
    change x - x ^ Nat.card (𝓞 K ⧸ t.asIdeal.under (𝓞 K)) ∈ t.asIdeal
    rw [← Ideal.Quotient.eq, map_pow, ← t.asIdeal.over_def p.asIdeal, Nat.card_eq_fintype_card]
    exact (DFunLike.congr_fun h (Ideal.Quotient.mk t.asIdeal x)).symm
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := h.mk_apply y
    rw [← t.asIdeal.over_def p.asIdeal, Nat.card_eq_fintype_card] at hy
    exact hy.symm

set_option maxHeartbeats 2400000 in
/-- Triviality on norms from `E` of a character with cyclic norm kernel for `L`
forces a `K`-embedding of `L` in `E`. -/
theorem exists_algHom_of_trivial_on_norm
    {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (κ : HeckeCharacter K) (hκ : κ.HasNormKernel L)
    (hN : ∀ x : IdeleClasses E, κ (ideleClassNorm (K := K) (L := E) x) = 1) :
    Nonempty (L →ₐ[K] E) := by
  classical
  let ME := IntermediateField.normalClosure K E (AlgebraicClosure K)
  let ML := IntermediateField.normalClosure K L (AlgebraicClosure K)
  let M := ME ⊔ ML
  let : NumberField M := NumberField.of_module_finite K M
  let jE : E →ₐ[K] M := (IntermediateField.inclusion (show ME ≤ M from le_sup_left)).comp
    ((normalClosure.algHomEquiv K E (AlgebraicClosure K)).symm IsAlgClosed.lift)
  let jL : L →ₐ[K] M := (IntermediateField.inclusion (show ML ≤ M from le_sup_right)).comp
    ((normalClosure.algHomEquiv K L (AlgebraicClosure K)).symm IsAlgClosed.lift)
  let : Algebra E M := jE.toRingHom.toAlgebra
  let : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun a => (jE.commutes a).symm
  let : Algebra L M := jL.toRingHom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun a => (jL.commutes a).symm
  let Good (p : FinitePlace K) := κ.IsUnramifiedAt p ∧ ∀ t : FinitePlacesAbove L p,
    t.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      orderOf (κ.finiteUniformizerValue p) = t.1.asIdeal.inertiaDeg (𝓞 K)
  have hGood : ∀ᶠ p in Filter.cofinite, Good p :=
    HeckeCharacter.cyclicNormKernelUnramifiedOrder K L κ hκ
  let S := (Filter.mem_cofinite.mp hGood).toFinset
  have hfix (g : M ≃ₐ[K] M) (hg : g ∈ jE.fieldRange.fixingSubgroup) : g.restrictNormal L = 1 := by
    obtain ⟨p, hp, w, how, huw, hf⟩ := chebotarevPrimeRealizationStatement K M g S
    let := how
    let := huw
    have hpG : Good p := by simpa [S] using hp
    let wE := w.under (𝓞 E)
    let wL := w.under (𝓞 L)
    let : wE.asIdeal.LiesOver p.asIdeal := liesOver_under_of_liesOver p w
    let : wL.asIdeal.LiesOver p.asIdeal := liesOver_under_of_liesOver p w
    have hfE := isArithFrobAt_under p w g (1 : E ≃ₐ[K] E)
      (fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg (jE x) ⟨x, rfl⟩) hf
    have hfL := isArithFrobAt_under p w g (g.restrictNormal L)
      (fun x => (AlgEquiv.restrictNormal_commutes g L x).symm) hf
    have hE : Algebra.IsUnramifiedAt (𝓞 K) wE.asIdeal :=
      Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) wE.asIdeal w.asIdeal
    have hL : Algebra.IsUnramifiedAt (𝓞 K) wL.asIdeal :=
      Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) wL.asIdeal w.asIdeal
    have he : Module.finrank (FiniteCompletion K p) (FiniteCompletion E wE) = 1 := by
      rw [localDegree_eq, Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul]
      exact (inertiaDeg_eq_one_iff_identity_frob p wE).mpr hfE
    have hcomponent (a : (FiniteCompletion K p)ˣ) : κ.finiteComponent p a = 1 := by
      let x := Units.map (FiniteExtension.completionMap p wE).toMonoidHom a
      have hx : FiniteExtension.localUnitNorm p wE x = a :=
        localNorm_units_completionMap_of_finrank_eq_one p wE he a
      rw [← hx, ← HeckeCharacter.normComp_finiteComponent (L := E) κ p ⟨wE, inferInstance⟩ x]
      exact hN _
    have hκp : κ.finiteUniformizerValue p = 1 := hcomponent _
    have hdeg := (hpG.2 ⟨wL, inferInstance⟩).2
    rw [hκp, orderOf_one] at hdeg
    exact eq_of_isArithFrobAt_mapAlgHom wL hL hfL
      ((inertiaDeg_eq_one_iff_identity_frob p wL).mp hdeg.symm)
  have hmem (x : L) : jL x ∈ jE.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup jE.fieldRange, IntermediateField.mem_fixedField_iff]
    intro g hg
    change g (algebraMap L M x) = algebraMap L M x
    rw [← AlgEquiv.restrictNormal_commutes, hfix g hg]
    rfl
  exact ⟨jE.equivFieldRange.symm.toAlgHom.comp (jL.codRestrict _ hmem)⟩

end Langlands.Global
