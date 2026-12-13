import Langlands.BaseChange.Unitary.PrincipalSeriesFixedLine
import Langlands.BaseChange.Unitary.PrincipalSeriesAdmissibility
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.CuspidalSupport.ConstituentSemisimple
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.SemidirectModularCharacter
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # The spherical summand of a unitary principal series -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open _root_.CategoryTheory SmoothRep MeasureTheory Aubert.General
open scoped NNReal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A D : SmoothRep.{0,u,v} ℂ G} (K : OpenSubgroup G)

/-- The irreducible span of the fixed vectors splits off the ambient representation. -/
def HasSphericalSummand (A : SmoothRep.{0,u,v} ℂ G) : Prop :=
  (subrepresentation A (sphericalSpan K A)).IsIrreducible ∧
  ∃ p : A ⟶ subrepresentation A (sphericalSpan K A),
    ∀ x : sphericalSpan K A, hom p x.val = x

theorem sphericalSpan_equiv_of_embedding
    (hA : Module.finrank ℂ (fixedVectors A.representation K.toSubgroup) = 1)
    (hi : D.IsIrreducible) (hf : Nontrivial (fixedVectors D.representation K.toSubgroup))
    (f : D ⟶ A) (hinj : Function.Injective (hom f)) :
    Nonempty (D.representation.Equiv (subrepresentation A (sphericalSpan K A)).representation) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors D.representation K.toSubgroup)
  let w := fixedVectorsMap (hom f) K.toSubgroup v
  have hw : w.val ≠ 0 := fun h => hv (Subtype.ext (hinj (h.trans (map_zero (hom f)).symm)))
  let S := sphericalSpan K A
  have hm (x : D) : hom f x ∈ S := by
    have hx : x ∈ Submodule.span ℂ (Set.range fun g => D.representation g v.val) := by
      rw [FiniteIndexRestriction.span_orbit_eq_top _ hi (fun h => hv (Subtype.ext h))]
      exact Submodule.mem_top
    suffices Submodule.span ℂ (Set.range fun g => D.representation g v.val) ≤
        S.toSubmodule.comap (hom f).toLinearMap from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change hom f (D.representation g v.val) ∈ S
    rw [(hom f).isIntertwining]
    exact S.apply_mem_toSubmodule g (fixed_mem_sphericalSpan K w)
  have hr : S.toSubmodule ≤ (hom f).toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, a, rfl⟩
    obtain ⟨c, hc⟩ := fixed_eq_smul K hA w.property hw a
    refine ⟨c • D.representation g v.val, ?_⟩
    change hom f _ = _
    rw [map_smul, (hom f).isIntertwining, ← hc, map_smul]
    rfl
  let j : D.representation.IntertwiningMap (subrepresentation A S).representation :=
    { toLinearMap := (hom f).toLinearMap.codRestrict S.toSubmodule hm
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext ((hom f).isIntertwining _ _ g x) }
  refine ⟨j.ofBijective ⟨fun _ _ h => hinj (congrArg S.toSubmodule.subtype h), fun x => ?_⟩⟩
  obtain ⟨y, hy⟩ := hr x.property
  exact ⟨y, Subtype.ext hy⟩

open scoped _root_.MonoidAlgebra in
theorem hasSphericalSummand_of_semisimple [IsTopologicalGroup G] (hK : IsCompact (K : Set G))
    (hA : Module.finrank ℂ (fixedVectors A.representation K.toSubgroup) = 1)
    (hs : Representation.IsSemisimpleRepresentation A.representation) :
    HasSphericalSummand K A := by
  let S := sphericalSpan K A
  let W := subrepresentation A S
  obtain ⟨D, hi, hD, hf, _⟩ := exists_unique_spherical_subquotient K hK hA
  obtain ⟨f, hinj⟩ := (CuspidalSupport.constituent_of_semisimple hs hD).1
  obtain ⟨e⟩ := sphericalSpan_equiv_of_embedding K hA hi
    (Module.nontrivial_of_finrank_eq_succ hf) f hinj
  refine ⟨(isIrreducible_iff_of_equiv e).mp hi, ?_⟩
  let : IsSemisimpleModule ℂ[G] A.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hs
  let j := Representation.IntertwiningMap.equivLinearMapAsModule W.representation
    A.representation (hom (subtype A S))
  have hj : Function.Injective j := subtype_injective A S
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property j hj
    (LinearMap.id : W.representation.asModule →ₗ[ℂ[G]] W.representation.asModule)
  refine ⟨ofHom ((Representation.IntertwiningMap.equivLinearMapAsModule
    A.representation W.representation).symm r), fun x => ?_⟩
  exact congrArg (fun t : W.representation.asModule →ₗ[ℂ[G]] W.representation.asModule => t x) hr

namespace BorelData

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G] (B : BorelData G)

private local instance : MeasurableSpace G := _root_.borel G
private local instance : BorelSpace G := ⟨rfl⟩

theorem semisimple_principalSeries_of_unitary
    [CompactSpace (Induction.LeftQuotient B.borel.P)]
    (hG : ∀ g : G, Measure.modularCharacter g = 1)
    (hM : ∀ x y : B.borel.M, x * y = y * x)
    (hd : Continuous B.decomposition.projection)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (χ : B.UnramifiedCharacter) (hχ : ∀ x, ‖(χ.toMonoidHom x : ℂ)‖ = 1) :
    Representation.IsSemisimpleRepresentation (B.principalSeries χ).representation := by
  let T := B.borel
  let : LocallyCompactSpace T.M := T.closed_M.locallyCompactSpace
  let : LocallyCompactSpace T.U := T.closed_U.locallyCompactSpace
  let : LocallyCompactSpace T.P := T.closed_P.locallyCompactSpace
  borelize (↥T.M)
  have hδU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U hU
  have hm (m : T.M) : Measure.modularCharacter m = 1 := by
    rw [modularCharacter_eq_innerConjugation]
    have he : innerConjugation m = ContinuousMulEquiv.refl T.M := by
      apply DFunLike.ext
      intro n
      change m * n * m⁻¹ = n
      rw [hM m n, mul_inv_cancel_right]
    rw [he, mulEquivHaarChar_refl]
  have hδ (p : T.P) : Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter T.U T.closed_U T.P B.decomposition.le_normalizer p : ℝ≥0) := by
    simpa only [HaarModulus.closedRestrictCharacter_eq] using
      B.decomposition.modularCharacter_eq_restrictCharacter_of_unimodular hd hm
        (by simpa only [IsUnimodularModulus, HaarModulus.closedNormalizerCharacter_eq]
          using hδU) p
  let A := χ.smoothCharacter.toSmoothRep
  have hAu : IsUnitarizable A.representation := by
    let c : InnerProductSpace.Core ℂ ℂ := InnerProductSpace.toCore
    refine ⟨{ toInnerProductCore := c, invariant := ?_ }⟩
    intro m
    change ∀ v w : ℂ,
      inner ℂ ((χ.toMonoidHom m : ℂ) • v) ((χ.toMonoidHom m : ℂ) • w) = inner ℂ v w
    intro v w
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hχ m,
      Complex.ofReal_one, one_pow, one_mul]
  have hp : Continuous B.borel.projection := by
    rw [← show B.decomposition.projection = B.borel.projection from
      DFunLike.ext _ _ B.decomposition_projection_eq]
    exact hd
  let E := equivOfIso (B.trivialRadical.normalizedInductionIso B.decomposition rfl hδU A)
  apply admissibleUnitarySemisimplicity G B.exists_compact_le _ _
    (B.isAdmissible_principalSeries hp χ)
  exact (isUnitarizable_iff_of_equiv E).mpr
    (normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace B.decomposition T.closed_U
      T.closed_P hG hδ A hAu)

/-- For unitary inducing characters both embeddings and quotient maps exist, even if the
principal series has other constituents. -/
theorem sphericalSummand_of_unitary
    [CompactSpace (Induction.LeftQuotient B.borel.P)]
    (hB : B.IsIwasawa)
    (hG : ∀ g : G, Measure.modularCharacter g = 1)
    (hM : ∀ x y : B.borel.M, x * y = y * x)
    (hd : Continuous B.decomposition.projection)
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (χ : B.UnramifiedCharacter) (hχ : ∀ x, ‖(χ.toMonoidHom x : ℂ)‖ = 1) :
    HasSphericalSummand B.level.openSubgroup (B.principalSeries χ) ∧
      ∀ V, B.IsSphericalConstituent χ V →
        V.IsSubrepresentation (B.principalSeries χ) ∧ V.IsQuotient (B.principalSeries χ) := by
  have hs := B.semisimple_principalSeries_of_unitary hG hM hd hU χ hχ
  exact ⟨hasSphericalSummand_of_semisimple B.level.openSubgroup B.level.isCompact
    (hB.finrank_fixedVectors_principalSeries χ) hs,
    fun _ hV => CuspidalSupport.constituent_of_semisimple hs hV.2.1⟩

end BorelData

end Langlands.BaseChange.Unitary.PrincipalSeries
