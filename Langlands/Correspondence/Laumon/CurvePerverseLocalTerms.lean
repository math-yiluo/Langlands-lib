import Langlands.Correspondence.Laumon.CurvePerverseLissityInputs
import Langlands.GroupScheme.ReducedBaseSmooth.DimensionBridge
import WeilConjectures.AlgebraicGeometry.Curve.DivisorSequence
import WeilConjectures.DeligneLaumon.AffineLine.Perverse

/-!
# Local terms of a shifted perverse sheaf on a curve

Facts about the local terms of `Langlands.Correspondence.Laumon.EulerPoincare` used by the
reduction of Laumon's lissity criterion (Lemme (2.2.1.1), p. 155):

* Laumon's Swan conductor `s(V)` is nonnegative (`ladicSwan_nonneg`), hence so are
  `lissePointSwan` and `sheafSwan`;
* the Swan conductor of the zero lisse sheaf vanishes (`lissePointSwan_eq_zero_of_isZero`), and
  the generic geometric stalk of a sheaf vanishes when its restriction to a nonempty open does
  (`isZero_genericStalk_of_isZero_restrict`);
* on a scheme locally of finite type over a finite field every nonempty open contains a closed
  point, a finite set of closed points has open complement, and on a smooth curve that complement
  contains the generic point;
* for a complex `K` whose Weil realization is perverse, with `F = 𝓗⁻¹K`, and granting
  `ClosedStalkVanishingStatement`: `r(K) = -rank F`, `r_z(K) = -dim F_z̄ + dim (𝓗⁰)_z̄`,
  `s_z(K) = -sw_z(F)`, and the cohomology sheaves other than `𝓗⁻¹K` restrict to zero on a
  nonempty open whose closed points are those where the stalk of `𝓗⁰` vanishes.
-/

noncomputable section

universe u uH uV

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Slopes

open ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- The slope summands of negative slope are zero. -/
theorem slopeSummand_eq_bot_of_neg (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    {μ : ℝ} (hμ : μ < 0) : slopeSummand f A μ = ⊥ := by
  unfold slopeSummand
  simp [hμ.ne, not_lt.2 hμ.le]

/-- Laumon's Swan conductor `s(V) = Σ_μ μ · dim V_μ` is nonnegative: the summands of negative
slope are zero. -/
theorem ladicSwan_nonneg (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) :
    0 ≤ ladicSwan f A := by
  unfold ladicSwan
  refine finsum_nonneg fun μ ↦ ?_
  rcases lt_or_ge μ 0 with hμ | hμ
  · rw [slopeSummand_eq_bot_of_neg f A hμ, finrank_bot, Nat.cast_zero, mul_zero]
  · positivity

end Slopes

section Sheaf

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Swan conductor of a lisse sheaf at a point is nonnegative. -/
theorem lissePointSwan_nonneg (U : C.Opens) [Nonempty U] (F : LisseSheaf ℓ U) (z : C) :
    0 ≤ lissePointSwan C ℓ U F z := by
  unfold lissePointSwan
  split_ifs
  · exact ladicSwan_nonneg _ _
  · exact le_rfl

/-- The Swan conductor of a sheaf at a point is nonnegative. -/
theorem sheafSwan_nonneg (F : AdicSheaf ℓ C) (z : C) : 0 ≤ sheafSwan C ℓ F z := by
  unfold sheafSwan
  split_ifs with h
  · have : Nonempty h.choose := h.choose_spec.1
    exact lissePointSwan_nonneg _ _ _
  · exact le_rfl

/-- The Swan conductor of the zero lisse sheaf vanishes at every point. -/
theorem lissePointSwan_eq_zero_of_isZero (U : C.Opens) [Nonempty U] {F : LisseSheaf ℓ U}
    (hF : IsZero F.obj) (z : C) : lissePointSwan C ℓ U F z = 0 := by
  unfold lissePointSwan
  split_ifs with hc
  · unfold completionSwan boundaryMonodromy
    have h0 : IsZero ((WeilCoefficients.toModuleCat ℓ).obj ((stalkFunctor ℓ
        (fieldGeometricPoint (placeDecompositionField C hc.some.W hc.some.Q)
          (SeparableClosure C.functionField))).obj ((AdicSheaf.forget _).obj
        ((henselianPoint C U hc.some.W hc.some.Q)^*ᵃ[ℓ].obj F.obj)))) := by
      apply Functor.map_isZero
      apply Functor.map_isZero
      apply Functor.map_isZero
      exact Functor.map_isZero _ hF
    have : Subsingleton (fieldMonodromyRepresentation ℓ
        (placeDecompositionField C hc.some.W hc.some.Q) (SeparableClosure C.functionField)
        (ProEtale.LisseSheaf.upperStar ℓ (henselianPoint C U hc.some.W hc.some.Q) F)) :=
      ModuleCat.subsingleton_of_isZero h0
    unfold ladicSwan
    refine finsum_eq_zero_of_forall_eq_zero fun μ ↦ ?_
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · rfl

/-- The generic geometric stalk of a sheaf vanishes if its restriction to a nonempty open does:
the generic geometric point factors through the open. -/
theorem isZero_genericStalk_of_isZero_restrict {F : AdicSheaf ℓ C} (U : C.Opens) [Nonempty U]
    (hF : IsZero ((U.ι)^*ᵃ[ℓ].obj F)) : IsZero (genericStalk ℓ C F) := by
  let t : Spec (.of (AlgebraicClosure C.functionField)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap C.functionField
      (AlgebraicClosure C.functionField))) ≫ curveGenericPoint C U
  have hpt : genericGeometricPoint C = t ≫ U.ι := by
    simp only [t, Category.assoc, curveGenericPoint, Scheme.Opens.fromSpecStalkOfMem_ι]
    rfl
  unfold genericStalk
  rw [hpt]
  refine Functor.map_isZero _ (IsZero.of_iso ?_
    ((Sheaf.Γ _ _).mapIso ((ProEtale.upperStarComp _ t U.ι).app _)))
  have h1 : IsZero ((U.ι)^*[WeilCoefficients.{u} ℓ].obj ((AdicSheaf.forget C).obj F)) :=
    (AdicSheaf.forget U).map_isZero hF
  exact (Sheaf.Γ _ _).map_isZero ((t)^*[WeilCoefficients.{u} ℓ].map_isZero h1)

end Sheaf

section Points

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]

/-- A point with finite residue field is closed. -/
theorem isClosed_singleton_of_mem_finitePoints {z : X.left} (hz : z ∈ X.left.finitePoints) :
    IsClosed ({z} : Set X.left) := by
  rw [Scheme.Hom.finitePoints_eq_closedPoints X.hom] at hz
  exact hz

/-- Every nonempty open subset of a scheme locally of finite type over a finite field contains a
closed point. -/
theorem exists_finitePoint_mem (U : X.left.Opens) (hU : (U : Set X.left).Nonempty) :
    ∃ z : X.left.finitePoints, z.1 ∈ U := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hzU, hz⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
  rw [← Scheme.Hom.finitePoints_eq_closedPoints X.hom] at hz
  exact ⟨⟨z, hz⟩, hzU⟩

/-- The complement of a finite set of closed points is open. -/
theorem isOpen_compl_image_finitePoints {S : Set X.left.finitePoints} (hS : S.Finite) :
    IsOpen (Subtype.val '' S)ᶜ := by
  have : Subtype.val '' S = ⋃ x ∈ S, ({x.1} : Set X.left) := by
    ext y
    simp [eq_comm]
  rw [this, isOpen_compl_iff]
  exact hS.isClosed_biUnion fun x _ ↦ isClosed_singleton_of_mem_finitePoints X x.2

/-- On a smooth curve, the generic point is not one of the closed points. -/
theorem genericPoint_notMem_image_finitePoints [SmoothOfRelativeDimension 1 X.hom]
    [IsIntegral X.left] (S : Set X.left.finitePoints) :
    genericPoint X.left ∉ Subtype.val '' S := by
  refine IsCurve.genericPoint_notMem ?_ ?_
  · simpa using Langlands.GroupScheme.ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      k X.left X.hom 1
  · rintro _ ⟨x, -, rfl⟩
    exact isClosed_singleton_of_mem_finitePoints X x.2

/-- The complement of a finite set of closed points, as an open subset. -/
def finitePointsComplement {S : Set X.left.finitePoints} (hS : S.Finite) : X.left.Opens :=
  ⟨(Subtype.val '' S)ᶜ, isOpen_compl_image_finitePoints X hS⟩

/-- A closed point lies in the complement of `S` exactly when it is not in `S`. -/
theorem mem_finitePointsComplement {S : Set X.left.finitePoints} (hS : S.Finite)
    (z : X.left.finitePoints) :
    z.1 ∈ finitePointsComplement X hS ↔ z ∉ S := by
  change z.1 ∉ Subtype.val '' S ↔ z ∉ S
  rw [Subtype.val_injective.mem_set_image]

/-- On a smooth curve, the complement of a finite set of closed points is nonempty: it contains
the generic point. -/
theorem nonempty_finitePointsComplement [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]
    {S : Set X.left.finitePoints} (hS : S.Finite) :
    ((finitePointsComplement X hS : X.left.Opens) : Set X.left).Nonempty :=
  ⟨genericPoint X.left, genericPoint_notMem_image_finitePoints X S⟩

end Points

section Perverse

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

/-- The stalk of `𝓗ⁱ` of the Weil realization at a closed point `z` has dimension zero exactly
when `z` is not in the support of `𝓗ⁱ`. -/
theorem stalkDimension_eq_zero_iff (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ)
    (z : X.left.finitePoints) :
    stalkDimension k ℓ X K i z = 0 ↔
      (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩;
        z ∉ WeilSheaf.support
          ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K))) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  change Module.finrank (PadicAlgCl ℓ) _ = 0 ↔ ¬ Nontrivial _
  rw [← Module.finrank_pos_iff (R := PadicAlgCl ℓ), Nat.pos_iff_ne_zero, not_not]

/-- If the Weil realization of `K` is perverse, then at every closed point the stalks of the
cohomology sheaves `𝓗ⁱ` of the Weil realization vanish for `i ≠ -1, 0`. -/
theorem stalkDimension_eq_zero_of_isCurvePerverse
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    {i : ℤ} (hi₁ : i ≠ -1) (hi₀ : i ≠ 0) (z : X.left.finitePoints) :
    stalkDimension k ℓ X K i z = 0 := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have hZ : IsZero ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)) := by
    rcases lt_trichotomy i 0 with h | h | h
    · exact hP.2.1 i (by omega)
    · exact absurd h hi₀
    · exact hP.1.1 i h
  rw [stalkDimension_eq_zero_iff, WeilSheaf.support_eq_empty_of_isZero hZ]
  exact Set.notMem_empty z

/-- The signed stalk rank of a complex with perverse Weil realization:
`r_z(K) = -dim (𝓗⁻¹)_z̄ + dim (𝓗⁰)_z̄`. -/
theorem stalkRank_eq_of_isCurvePerverse {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    (z : X.left.finitePoints) :
    stalkRank k ℓ X K z =
      -(stalkDimension k ℓ X K (-1) z : ℤ) + (stalkDimension k ℓ X K 0 z : ℤ) := by
  unfold stalkRank
  rw [finsum_eq_sum_of_support_subset _ (s := {-1, 0}) ?_, Finset.sum_pair (by norm_num)]
  · simp
  · intro i hi
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    apply hi
    simp only [stalkDimension_eq_zero_of_isCurvePerverse hP h.1 h.2 z, Nat.cast_zero, mul_zero]

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]

/-- **The open complement of the support of `𝓗⁰`.** Granting `ClosedStalkVanishingStatement`,
if the Weil realization of `K` is perverse, there is a nonempty open `V` of `X` whose closed
points are exactly those where the stalk of `𝓗⁰` of the Weil realization vanishes, and on which
every cohomology sheaf `𝓗ⁱK` with `i ≠ -1` restricts to zero. -/
theorem exists_open_isZero_of_isCurvePerverse (hvan : ClosedStalkVanishingStatement.{u})
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K)) :
    ∃ V : X.left.Opens, (V : Set X.left).Nonempty ∧
      (∀ z : X.left.finitePoints, z.1 ∈ V ↔ stalkDimension k ℓ X K 0 z = 0) ∧
      ∀ i : ℤ, i ≠ -1 → IsZero ((V.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have hmem : ∀ z : X.left.finitePoints,
      z.1 ∈ finitePointsComplement X hP.1.2 ↔ stalkDimension k ℓ X K 0 z = 0 := fun z ↦ by
    rw [mem_finitePointsComplement, stalkDimension_eq_zero_iff]
  refine ⟨finitePointsComplement X hP.1.2, nonempty_finitePointsComplement X hP.1.2, hmem,
    fun i hi ↦ hvan k ℓ X K i _ fun z hz ↦ ?_⟩
  by_cases hi₀ : i = 0
  · subst hi₀
    exact (hmem z).1 hz
  · exact stalkDimension_eq_zero_of_isCurvePerverse hP hi hi₀ z

/-- The signed generic rank of a complex with perverse Weil realization, granting
`ClosedStalkVanishingStatement`: `r(K) = -rank 𝓗⁻¹K`. -/
theorem genericRank_eq_of_isCurvePerverse (hvan : ClosedStalkVanishingStatement.{u})
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K)) :
    genericRank ℓ X.left K = -(Module.finrank (PadicAlgCl ℓ)
      (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) : ℤ) := by
  obtain ⟨V, ⟨x, hx⟩, -, hV⟩ := exists_open_isZero_of_isCurvePerverse hvan hP
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  unfold genericRank
  rw [finsum_eq_single _ (-1 : ℤ) fun i hi ↦ ?_]
  · simp
  · have : Subsingleton (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) :=
      ModuleCat.subsingleton_of_isZero (isZero_genericStalk_of_isZero_restrict V (hV i hi))
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- The signed Swan term of a complex with perverse Weil realization, granting
`LocalTermsStatement` and `ClosedStalkVanishingStatement`: `s_z(K) = -sw_z(𝓗⁻¹K)`. -/
theorem localSwanTerm_eq_of_isCurvePerverse (hlt : LocalTermsStatement.{u})
    (hvan : ClosedStalkVanishingStatement.{u}) {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K)) (z : X.left) :
    localSwanTerm X.left ℓ K z = -sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K (-1)) z := by
  obtain ⟨V, ⟨x, hx⟩, -, hV⟩ := exists_open_isZero_of_isCurvePerverse hvan hP
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  unfold localSwanTerm
  rw [finsum_eq_single _ (-1 : ℤ) fun i hi ↦ ?_]
  · simp
  · rw [((hlt k ℓ X).2.1 K).2.2.2.2.2.1 i V (IsAdicLisseSheaf.of_isZero (hV i hi)) z,
      lissePointSwan_eq_zero_of_isZero V (hV i hi) z, mul_zero]

end Perverse

end Langlands.Henniart.Laumon
