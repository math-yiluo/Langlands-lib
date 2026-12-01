import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilCompactEuler
import Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks
import WeilConjectures.WeilSheaf.OpenClosedTriangle
import WeilConjectures.WeilSheaf.DirectImageRestriction
import WeilConjectures.WeilSheaf.StalkRationalPoint
import WeilConjectures.WeilSheaf.FinitePointCohomology
import WeilConjectures.WeilSheaf.TraceFunctionOps
import WeilConjectures.AlgebraicGeometry.ProEtale.SepClosedPointLift
import WeilConjectures.PointCount

/-!
# Localization of the compact-support Euler characteristic of a Weil complex

Let `X` be a separated scheme of finite type over a finite field `k₀`, `j : U ↪ X` an open
immersion whose complement is a finite set of points, and `K` a Weil complex on `X`. This file
proves

`χ_c(X_k̄, K) = χ_c(U_k̄, j^*K) + Σ_{x ∉ U} deg(x) · Σ_i (-1)^i dim (𝓗^i K)_x̄`

(`AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_eq_add_finsum_compl`), the sum
running over the closed points of `X` outside `U`. It is assembled from:

* `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_openClosed`: for a closed immersion
  `i : Z ↪ X` with open complement `j : U ↪ X`, `χ_c(X, K) = χ_c(U, j^*K) + χ_c(Z, i^*K)`, the
  additivity of the Euler characteristic along the triangle `Ra_{U!} j^*K → Ra_{X!} K →
  Ra_{Z!} i^*K →` on `Spec k₀`;
* `AlgebraicGeometry.WeilComplex.compactEulerCharacteristic_eq_finsum_finitePoints`: for a
  quasi-finite separated `k₀`-scheme `Z` of finite type,
  `χ_c(Z, M) = Σ_z deg(z) · Σ_i (-1)^i dim (𝓗^i M)_z̄`, the degree-weighted stalk formula of
  `AlgebraicGeometry.WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek` for the
  structure morphism `Z → Spec k₀`, the stalk of a Weil sheaf on `Spec k₀` being its space of
  global sections.

The closed complement is the reduced closed subscheme on `X ∖ U`
(`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`). The open–closed triangle of
compactly supported direct images is the compact-support analogue of the exact sequence of
cohomology relative to a closed subset in Raynaud, Séminaire Bourbaki 286 (1965), §3, printed
p. 133. Raynaud's sequence uses ordinary cohomology on `U` and cohomology with support in the
removed points; here the terms are the compactly supported cohomology of `j^*K` on `U`, of `K`
on `X` and of `i^*K` on the closed complement. The computation at finitely many points
corresponds to the case of sheaves concentrated at finitely many points in Raynaud, §4,
printed p. 136.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated

-- Weil complexes are defined with the derived category of `HasDerivedCategory.ofIsGrothendieckAbelian`.
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry

namespace WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

section OpenClosed

/-- **Additivity of the compact-support Euler characteristic along an open–closed
decomposition.** For a closed immersion `i : Z ↪ X` with open complement `j : U ↪ X` of separated
`k₀`-schemes of finite type and a Weil complex `K` on `X`,
`χ_c(X_k̄, K) = χ_c(U_k̄, j^*K) + χ_c(Z_k̄, i^*K)`. -/
theorem compactEulerCharacteristic_openClosed {U X Z : Scheme.{u}}
    [U.Over (Spec (CommRingCat.of k₀))] [X.Over (Spec (CommRingCat.of k₀))]
    [Z.Over (Spec (CommRingCat.of k₀))]
    [IsSeparated (U ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (U ↘ Spec (CommRingCat.of k₀))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
    [IsSeparated (Z ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Z ↘ Spec (CommRingCat.of k₀))]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (CommRingCat.of k₀))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of k₀))]
    (hij : Set.range i.base = (Set.range j.base)ᶜ) (K : WeilComplex k₀ l X) :
    K.compactEulerCharacteristic =
      ((upperStar j).obj K).compactEulerCharacteristic +
        ((upperStar i).obj K).compactEulerCharacteristic := by
  obtain ⟨α, β, γ, h⟩ := exists_distTriang_derivedLowerShriek_structure_openClosed j i hij K
  rw [compactEulerCharacteristic_eq_cohomologyEulerCharacteristic K,
    compactEulerCharacteristic_eq_cohomologyEulerCharacteristic ((upperStar j).obj K),
    compactEulerCharacteristic_eq_cohomologyEulerCharacteristic ((upperStar i).obj K)]
  exact cohomologyEulerCharacteristic_of_distTriang (Triangle.mk α β γ) h

end OpenClosed

section Point

/-- The point of `Spec k₀`, a point with finite residue field. -/
def specFinitePoint : (Spec (CommRingCat.of k₀)).finitePoints :=
  ⟨_, Scheme.Hom.mem_finitePoints_of_comp_eq_id (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀))
      (𝟙 _) (Category.id_comp _) (IsLocalRing.closedPoint k₀)⟩

/-- The point of `Spec k₀` has degree one over `k₀`. -/
theorem degreeOver_specFinitePoint (y : (Spec (CommRingCat.of k₀)).finitePoints) :
    (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)).degreeOver y.1 = 1 := by
  obtain rfl : y = specFinitePoint := Subtype.ext (Subsingleton.elim _ _)
  exact Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ (𝟙 _) (Category.id_comp _) _

/-- **The stalk of a Weil sheaf on `Spec k₀` is its space of global sections**: the geometric
point `s : Spec k̄₀ → (Spec k₀)_{k̄₀}` over the point of `Spec k₀`, with codomain the geometric
fibre `(Spec k₀)_{k̄₀} = Spec k₀ ×_{Spec k₀} Spec k̄₀`, is an isomorphism, so the restriction
`Γ((Spec k₀)_{k̄₀}, G) → G_s` of global sections on the geometric fibre to the stalk at `s` is
bijective. -/
theorem finrank_stalk_spec (G : WeilSheaf k₀ l (Spec (CommRingCat.of k₀)))
    (y : (Spec (CommRingCat.of k₀)).finitePoints) :
    Module.finrank (PadicAlgCl l) (G.stalk y).carrier =
      Module.finrank (PadicAlgCl l) G.globalSections.carrier := by
  set s := (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)).geometricFiberPointOfFinitePoint y
  have : IsIso (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)) :=
    inferInstanceAs (IsIso (𝟙 _))
  have : IsIso
      (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)).geometricFiberToAlgebraicClosure :=
    pullback_snd_iso_of_left_iso _ _
  have : IsIso s := isIso_of_comp_hom_eq_id _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure' _ y)
  exact (WeilCoefficients.linearEquivOfIso (asIso (G.globalSectionsToStalkObj s))).finrank_eq.symm

/-- The Euler characteristic of a Weil complex on `Spec k₀` is the alternating sum of the
dimensions of the stalks of its cohomology sheaves at the point. -/
theorem cohomologyEulerCharacteristic_eq_finsum_stalk
    (N : WeilComplex k₀ l (Spec (CommRingCat.of k₀)))
    (y : (Spec (CommRingCat.of k₀)).finitePoints) :
    N.cohomologyEulerCharacteristic = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      (Module.finrank (PadicAlgCl l) (((homologySheaf i).obj N).stalk y).carrier : ℤ) :=
  finsum_congr fun i ↦ by rw [finrank_stalk_spec]; rfl

/-- **The compact-support Euler characteristic of a quasi-finite scheme.** For a separated
quasi-finite `k₀`-scheme `Z` of finite type and a Weil complex `M` on `Z`,
`χ_c(Z_k̄, M) = Σ_z deg(z) · Σ_i (-1)^i dim (𝓗^i M)_z̄`, the sum running over the (finitely many)
closed points of `Z`. -/
theorem compactEulerCharacteristic_eq_finsum_finitePoints {Z : Scheme.{u}}
    [Z.Over (Spec (CommRingCat.of k₀))] [IsSeparated (Z ↘ Spec (CommRingCat.of k₀))]
    [LocallyQuasiFinite (Z ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Z ↘ Spec (CommRingCat.of k₀))] (M : WeilComplex k₀ l Z) :
    M.compactEulerCharacteristic = ∑ᶠ z : Z.finitePoints,
      ((Z ↘ Spec (CommRingCat.of k₀)).degreeOver z.1 : ℤ) *
        ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
          (Module.finrank (PadicAlgCl l) (((homologySheaf i).obj M).stalk z).carrier : ℤ) := by
  have key := degreeOver_mul_stalkEuler_derivedLowerShriek (Z ↘ Spec (CommRingCat.of k₀)) M
    specFinitePoint
  rw [degreeOver_specFinitePoint, Nat.cast_one, one_mul] at key
  rw [compactEulerCharacteristic_eq_cohomologyEulerCharacteristic,
    cohomologyEulerCharacteristic_eq_finsum_stalk _ specFinitePoint, key]
  exact finsum_congr fun z ↦ by
    rw [finsum_eq_if, ite_eq_left (Subsingleton.elim _ _)]

end Point

section Complement

variable {X U : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [U.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (U ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (U ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (U ↘ Spec (CommRingCat.of k₀))]

/-- **Localization of the compact-support Euler characteristic.** For an open immersion
`j : U ↪ X` of separated `k₀`-schemes of finite type whose complement is finite and a Weil complex
`K` on `X`,
`χ_c(X_k̄, K) = χ_c(U_k̄, j^*K) + Σ_{x ∉ U} deg(x) · Σ_i (-1)^i dim (𝓗^i K)_x̄`,
the sum running over the closed points of `X` outside `U`. -/
theorem compactEulerCharacteristic_eq_add_finsum_compl (j : U ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (CommRingCat.of k₀))] (hU : (Set.range j.base)ᶜ.Finite)
    (K : WeilComplex k₀ l X) :
    K.compactEulerCharacteristic = ((upperStar j).obj K).compactEulerCharacteristic +
      ∑ᶠ (x : X.finitePoints) (_ : x.1 ∉ Set.range j.base),
        ((X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 : ℤ) *
          ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
            (Module.finrank (PadicAlgCl l) (((homologySheaf i).obj K).stalk x).carrier : ℤ) := by
  -- the reduced closed subscheme on the complement of `U`
  let C : TopologicalSpace.Closeds X :=
    ⟨(Set.range j.base)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  let _ : I.subscheme.Over (Spec (CommRingCat.of k₀)) := ⟨i ≫ X ↘ Spec (CommRingCat.of k₀)⟩
  have : i.IsOver (Spec (CommRingCat.of k₀)) := ⟨rfl⟩
  have hi : I.subscheme ↘ Spec (CommRingCat.of k₀) = i ≫ X ↘ Spec (CommRingCat.of k₀) := rfl
  have hij : Set.range i.base = (Set.range j.base)ᶜ := by
    have := I.range_subschemeι
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    exact this
  have : IsSeparated (I.subscheme ↘ Spec (CommRingCat.of k₀)) := by rw [hi]; infer_instance
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of k₀)) := by
    rw [hi]; infer_instance
  have : QuasiCompact (I.subscheme ↘ Spec (CommRingCat.of k₀)) := by rw [hi]; infer_instance
  have hinj : Function.Injective i.base := i.isClosedEmbedding.injective
  have : Finite (Set.range i.base) := by rw [hij]; exact hU.to_subtype
  have : Finite I.subscheme := Finite.of_injective_finite_range hinj
  have : LocallyQuasiFinite (I.subscheme ↘ Spec (CommRingCat.of k₀)) :=
    .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
  rw [compactEulerCharacteristic_openClosed j i hij K,
    compactEulerCharacteristic_eq_finsum_finitePoints ((upperStar i).obj K)]
  congr 1
  -- reindex the closed points of the complement
  have : ∀ z : I.subscheme, IsIso (i.residueFieldMap z) := fun z ↦
    Scheme.Hom.isIso_residueFieldMap i z
  let e : I.subscheme.finitePoints ≃ {x : X.finitePoints // x.1 ∉ Set.range j.base} :=
    Equiv.ofBijective
      (fun z ↦ ⟨⟨i.base z.1, (Scheme.Hom.mem_finitePoints_iff_of_isIso i z.1).2 z.2⟩, by
        rw [← Set.mem_compl_iff, ← hij]; exact ⟨z.1, rfl⟩⟩)
      ⟨fun a b hab ↦ Subtype.ext (hinj (congrArg (fun x ↦ x.1.1) hab)), fun x ↦ by
        obtain ⟨z, hz⟩ : x.1.1 ∈ Set.range i.base := by rw [hij]; exact x.2
        exact ⟨⟨z, (Scheme.Hom.mem_finitePoints_iff_of_isIso i z).1 (hz ▸ x.1.2)⟩,
          Subtype.ext (Subtype.ext hz)⟩⟩
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv e]
  refine finsum_congr fun z ↦ ?_
  have hdeg : (I.subscheme ↘ Spec (CommRingCat.of k₀)).degreeOver z.1 =
      (X ↘ Spec (CommRingCat.of k₀)).degreeOver (i.base z.1) :=
    Scheme.Hom.degreeOver_comp_of_isIso i (X ↘ Spec (CommRingCat.of k₀)) z.1
  rw [hdeg]
  congr 1
  refine finsum_congr fun n ↦ ?_
  congr 2
  rw [WeilSheaf.finrank_stalk_congr (homologySheafUpperStarIso i n K) z]
  obtain ⟨E⟩ := WeilSheaf.nonempty_equiv_stalk_upperStar i ((homologySheaf n).obj K) z (e z).1
    rfl hdeg
  exact E.toLinearEquiv.finrank_eq

end Complement

end WeilComplex

end AlgebraicGeometry
