import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import Langlands.Correspondence.Laumon.CurvePerverseLissityReduction
import Langlands.Correspondence.Laumon.LisseStalkDimension
import WeilConjectures.WeilSheaf.LisseLocus
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseStalk

/-!
# A perverse complex lisse at the closed points of an open

This module proves `Langlands.Henniart.Laumon.PerverseLisseOpenStatement`: if the Weil
realization of a bounded constructible complex `K` on a smooth curve `X` over a finite field is
perverse and `K` is lisse at every closed point of an open `U`, then every cohomology sheaf
`𝓗ⁱK` is lisse on `U` and vanishes there for `i ≠ -1`; likewise on `X` itself when `K` is lisse
at every closed point of `X`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Glue

variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Scheme.{u}}

/-- A sheaf is lisse on an open `U` if every point of `U` has an open neighbourhood in `C` on
which the sheaf is lisse: lissity is Zariski local on `U`. -/
theorem isAdicLisseSheaf_upperStar_ι_of_forall {F : AdicSheaf ℓ C} (U : C.Opens)
    (h : ∀ x ∈ U, ∃ W : C.Opens, x ∈ W ∧ IsAdicLisseSheaf ((W.ι)^*ᵃ[ℓ].obj F)) :
    IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F) := by
  refine IsAdicLisseSheaf.of_forall_exists_opens fun y ↦ ?_
  obtain ⟨W, hyW, hW⟩ := h (U.ι y) y.2
  refine ⟨U.ι ⁻¹ᵁ W, hyW, ?_⟩
  have heq : (U.ι ∣_ W) ≫ W.ι = (U.ι ⁻¹ᵁ W).ι ≫ U.ι := morphismRestrict_ι U.ι W
  exact IsAdicLisseSheaf.of_iso (((adicUpperStarComp ℓ (U.ι ∣_ W) W.ι).app F).symm ≪≫
    (adicUpperStarCongr ℓ heq).app F ≪≫ (adicUpperStarComp ℓ (U.ι ⁻¹ᵁ W).ι U.ι).app F)
    (hW.upperStar (U.ι ∣_ W))

end Glue

section Curve

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

omit [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- Every point `x` of `X` specializes to a closed point of each open containing `x`: the closure
of `x` meets the open in a nonempty locally closed set, which contains a closed point because
`X` is Jacobson. -/
theorem exists_finitePoint_specializes (U : X.left.Opens) {x : X.left} (hx : x ∈ U) :
    ∃ z : X.left.finitePoints, z.1 ∈ U ∧ x ⤳ z.1 := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, ⟨hzU, hzx⟩, hz⟩ := nonempty_inter_closedPoints (Z := (U : Set X.left) ∩
      closure {x}) ⟨x, hx, subset_closure rfl⟩
    (U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  rw [← Scheme.Hom.finitePoints_eq_closedPoints X.hom] at hz
  exact ⟨⟨z, hz⟩, hzU, specializes_iff_mem_closure.2 hzx⟩

omit [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] [QuasiCompact X.hom] in
/-- If `K` is lisse at every closed point of an open `U`, then each point of `U` has an open
neighbourhood on which every cohomology sheaf of `K` is lisse. -/
theorem exists_opens_isAdicLisseSheaf_of_isLisseAtPoint
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (U : X.left.Opens) (hK : ∀ z : X.left.finitePoints, z.1 ∈ U → IsLisseAtPoint ℓ X.left K z.1)
    (i : ℤ) {x : X.left} (hx : x ∈ U) :
    ∃ W : X.left.Opens, x ∈ W ∧
      IsAdicLisseSheaf ((W.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  obtain ⟨z, hzU, hxz⟩ := exists_finitePoint_specializes U hx
  obtain ⟨V, hzV, hV⟩ := hK z hzU
  exact ⟨V, hxz.mem_open V.isOpen hzV, hV i⟩

/-- If the Weil realization of `K` is perverse, then at every closed point outside the finite
support of `𝓗⁰` the stalks of the cohomology sheaves `𝓗ⁱ` with `i ≠ -1` vanish. -/
theorem stalkDimension_eq_zero_of_mem_finitePointsComplement
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    {i : ℤ} (hi : i ≠ -1) {z : X.left.finitePoints}
    (hz : z.1 ∈ finitePointsComplement X hP.1.2) :
    stalkDimension k ℓ X K i z = 0 := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  by_cases hi₀ : i = 0
  · subst hi₀
    rw [stalkDimension_eq_zero_iff]
    exact (mem_finitePointsComplement X hP.1.2 z).1 hz
  · exact stalkDimension_eq_zero_of_isCurvePerverse hP hi hi₀ z

/-- A cohomology sheaf of `K` whose restriction to an irreducible open `U` is lisse vanishes on
`U` if its stalk at one closed point of `U` vanishes. -/
theorem isZero_upperStar_ι_of_stalkDimension_eq_zero
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧} {i : ℤ} (U : X.left.Opens)
    [IrreducibleSpace U]
    (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)))
    {z : X.left.finitePoints} (hzU : z.1 ∈ U) (hz : stalkDimension k ℓ X K i z = 0) :
    IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  have hs : (X.hom.geometricFiberPointOfFinitePoint z ≫ X.hom.geometricFiberProj).base
      (IsLocalRing.closedPoint (AlgebraicClosure k)) ∈ U := by
    rw [X.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z]
    exact hzU
  obtain ⟨t, ht⟩ := exists_comp_ι_eq U _ hs
  refine (hU.isZero_iff_finrank_geometricStalkFunctor_eq_zero t).2 ?_
  rw [← finrank_geometricStalkFunctor_comp, ht, ← stalkDimension_eq_finrank_geometricStalkFunctor]
  exact hz

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]

/-- The clause of `PerverseLisseOpenStatement` for an open `U`. -/
theorem perverseLisseOpen_opens {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    (U : X.left.Opens)
    (hK : ∀ z : X.left.finitePoints, z.1 ∈ U → IsLisseAtPoint ℓ X.left K z.1) :
    (∀ i : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) ∧
      ∀ i : ℤ, i ≠ -1 → IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  have hL : ∀ i : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) :=
    fun i ↦ isAdicLisseSheaf_upperStar_ι_of_forall U fun x hx ↦
      exists_opens_isAdicLisseSheaf_of_isLisseAtPoint U hK i hx
  refine ⟨hL, fun i hi ↦ ?_⟩
  by_cases hne : Nonempty U
  · obtain ⟨y⟩ := hne
    have : Nonempty U := ⟨y⟩
    have : IrreducibleSpace U := inferInstance
    have hgen : genericPoint X.left ∈ U :=
      (genericPoint_spec X.left).mem_open_set_iff U.isOpen |>.mpr ⟨y.1, trivial, y.2⟩
    obtain ⟨z, hz⟩ := exists_finitePoint_mem X (U ⊓ finitePointsComplement X hP.1.2)
      ⟨genericPoint X.left, hgen, genericPoint_notMem_image_finitePoints X _⟩
    exact isZero_upperStar_ι_of_stalkDimension_eq_zero U (hL i) hz.1
      (stalkDimension_eq_zero_of_mem_finitePointsComplement hP hi hz.2)
  · have : IsEmpty U := not_nonempty_iff.1 hne
    exact isZero_adicSheaf_of_isEmpty ℓ _

/-- The clause of `PerverseLisseOpenStatement` for `X` itself. -/
theorem perverseLisseOpen_top {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    (hK : ∀ z : X.left.finitePoints, IsLisseAtPoint ℓ X.left K z.1) :
    (∀ i : ℤ, IsAdicLisseSheaf (curveCohomologySheaf ℓ X.left K i)) ∧
      ∀ i : ℤ, i ≠ -1 → IsZero (curveCohomologySheaf ℓ X.left K i) := by
  have hL : ∀ i : ℤ, IsAdicLisseSheaf (curveCohomologySheaf ℓ X.left K i) :=
    fun i ↦ IsAdicLisseSheaf.of_forall_exists_opens fun x ↦
      exists_opens_isAdicLisseSheaf_of_isLisseAtPoint ⊤ (fun z _ ↦ hK z) i (Set.mem_univ x)
  refine ⟨hL, fun i hi ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_finitePoint_mem X (finitePointsComplement X hP.1.2)
    (nonempty_finitePointsComplement X hP.1.2)
  refine ((hL i).isZero_iff_finrank_geometricStalkFunctor_eq_zero
    (X.hom.geometricFiberPointOfFinitePoint z ≫ X.hom.geometricFiberProj)).2 ?_
  rw [← stalkDimension_eq_finrank_geometricStalkFunctor]
  exact stalkDimension_eq_zero_of_mem_finitePointsComplement hP hi hz

end Curve

/-- **A perverse complex lisse at the closed points of an open** (`PerverseLisseOpenStatement`). -/
theorem perverseLisseOpen : PerverseLisseOpenStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ K hP
  exact ⟨fun U hK ↦ perverseLisseOpen_opens hP U hK, fun hK ↦ perverseLisseOpen_top hP hK⟩

end Langlands.Henniart.Laumon
