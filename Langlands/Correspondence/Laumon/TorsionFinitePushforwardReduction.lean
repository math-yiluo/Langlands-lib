import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaSteps
import Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.CurveRiemannHurwitz

/-!
# Reduction of the finite direct image step of the finite-coefficient Euler characteristic formula

`Langlands.Henniart.Laumon.TorsionFinitePushforwardStatement` (Raynaud 1965, §4, Lemme 1) says:
for a finite morphism `f : Y ⟶ X` of proper smooth integral curves over a finite field `k`,
étale over a nonempty open `U ⊆ X` with nonempty preimage `V = f⁻¹(U)`, and a finite locally
constant étale sheaf `G` of modules over a finite field `Λ` of characteristic different from that
of `k` on `V`, the Euler characteristic formula `TorsionEulerPoincareFormulaHolds` holds for `G`
on `V ⊆ Y` if and only if it holds for `(f|_U)_* G` on `U ⊆ X`.

This file states the four facts used in Raynaud's proof as separate propositions and derives the
target from them (`torsionFinitePushforwardStatement_of_inputs`):

* `TorsionCompactCohomologyFiniteLowerStarStatement`: compactly supported cohomology is unchanged
  by a finite direct image;
* `TorsionGenericRankFiniteLowerStarStatement`: the generic rank of `(f|_U)_* G` is
  `[K(Y) : K(X)] · rank(G)`;
* `TorsionOpenCurveRiemannHurwitzStatement`: the Hurwitz formula for the compact-support Euler
  characteristics of `V` and `U` with constant coefficients;
* `TorsionPointSwanFiniteLowerStarStatement`: the Swan conductor of `(f|_U)_* G` at a closed
  point outside `U`, the conductor formula for an induced module.

## Main results

* `Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict`: a finite morphism of integral
  schemes that is étale over an open with nonempty preimage maps the generic point to the generic
  point.
* `finsum_notMem_finsum_fibre`: for a finite morphism `f` over a field, regrouping a sum over the
  points of `Y` with finite residue field (`Scheme.finitePoints`) outside `f⁻¹(U)` by the fibres
  above the points of `X` with finite residue field outside `U`. Over a finite field, for
  schemes locally of finite type, these are the closed points.
* `TorsionFinitePushforwardInputStatement`: the conjunction of the four inputs.
* `torsionCompactEulerCharacteristic_lowerStar`: `χ_c(U_k̄, (f|_U)_* G) = χ_c(V_k̄, G)` from the
  first input.
* `torsionFinitePushforwardStatement_of_inputs`: the four inputs imply
  `TorsionFinitePushforwardStatement`.
* `TorsionFinitePushforwardReductionStatement`: this implication as a proposition, proved by
  `torsionFinitePushforwardReduction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

section Points

/-- A finite morphism of integral schemes that is étale over an open `U` of the target with
nonempty preimage maps the generic point to the generic point. -/
theorem Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] (U : X.Opens)
    [Nonempty (f ⁻¹ᵁ U)] [Etale (f ∣_ U)] : f (genericPoint Y) = genericPoint X := by
  obtain ⟨y₀⟩ := ‹Nonempty (f ⁻¹ᵁ U)›
  have hW : IsOpen (Subtype.val '' Set.range (f ∣_ U) : Set X) :=
    U.isOpen.isOpenMap_subtype_val _ (f ∣_ U).isOpenMap.isOpen_range
  have hη : genericPoint X ∈ (Subtype.val '' Set.range (f ∣_ U) : Set X) :=
    ((genericPoint_spec X).mem_open_set_iff hW).mpr ⟨_, trivial, _, ⟨y₀, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hη
  rw [morphismRestrict_base_coe] at hy
  rw [← Scheme.Hom.eq_genericPoint_of_apply_eq f hy]
  exact hy

end Points

section Sums

variable {k : Type u} [Field k] [Finite k] {X Y : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsIntegral X.left] [LocallyOfFiniteType Y.hom] (f : Y ⟶ X) [IsFinite f.left]
  (U : X.left.Opens) [Nonempty U]

omit [Finite k] [LocallyOfFiniteType Y.hom] in
/-- Regrouping by fibres, for a finite morphism `f : Y ⟶ X` over a field `k` and a nonempty open
`U` of `X`: a sum over the points `z ∉ U` of `X` with finite residue field of sums over the
points `y ↦ z` of `Y` with finite residue field is the sum over the points `y ∉ f⁻¹(U)` of `Y`
with finite residue field. The field `k` need not be finite; when it is finite and `X`, `Y` are
locally of finite type over `k`, the points with finite residue field are the closed points. -/
theorem finsum_notMem_finsum_fibre {M : Type*} [AddCommMonoid M]
    (g : Y.left.finitePoints → M) :
    ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
        ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = z.1), g y =
      ∑ᶠ (y : Y.left.finitePoints) (_ : y.1 ∉ f.left ⁻¹ᵁ U), g y := by
  classical
  have hT : {z : X.left.finitePoints | z.1 ∉ U}.Finite :=
    (finite_compl_of_smoothOfRelativeDimension_one X U).preimage Subtype.val_injective.injOn
  rw [finsum_prop_eq_finset_sum hT.toFinset (fun z ↦ by simp)]
  simp_rw [finsum_finitePoints_fibre_eq_sum f]
  rw [← Finset.sum_biUnion]
  · refine (finsum_prop_eq_finset_sum _ (fun y ↦ ?_) g).symm
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Scheme.Hom.mem_preimage]
    constructor
    · rintro ⟨z, hz, hyz⟩
      rwa [hyz]
    · intro hy
      exact ⟨⟨f.left y.1, Scheme.Hom.map_mem_finitePoints f.left y.2⟩, hy, rfl⟩
  · intro z₁ _ z₂ _ hne
    refine Finset.disjoint_left.mpr fun y h₁ h₂ ↦ hne (Subtype.ext ?_)
    rw [mem_fibreFinset] at h₁ h₂
    exact h₁.symm.trans h₂

end Sums

section Inputs

set_option synthInstance.maxHeartbeats 400000 in
/-- **Compactly supported cohomology of a finite direct image.** Let `a : S ⟶ Spec k` and
`b : T ⟶ Spec k` be quasi-compact compactifiable morphisms to the spectrum of a field `k`,
`g : T ⟶ S` a finite morphism with `g ≫ a = b`, and `Λ` a finite field whose characteristic
differs from that of `k`. For every étale sheaf `G` of `Λ`-modules on `T` and every `i`,
`H^i_c(S_k̄, g_* G) ≅ H^i_c(T_k̄, G)`. -/
def TorsionCompactCohomologyFiniteLowerStarStatement : Prop :=
  ∀ (k : Type u) [Field k] (S T : Scheme.{u}) (a : S ⟶ Spec (.of k)) (b : T ⟶ Spec (.of k))
    [HasCompactification a] [HasCompactification b] [QuasiCompact a] [QuasiCompact b]
    (g : T ⟶ S) [IsFinite g], g ≫ a = b →
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ ≠ ringChar k →
    ∀ (G : Sheaf (Scheme.smallEtaleTopology T) (ModuleCat.{u + 1} Λ)) (i : ℤ),
      Nonempty (torsionCompactCohomology Λ a ((g)_*[ModuleCat.{u + 1} Λ].obj G) i ≅
        torsionCompactCohomology Λ b G i)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The generic rank of a finite direct image.** Let `f : D ⟶ C` be a finite morphism of
integral schemes, `U ⊆ C` a nonempty open with nonempty preimage over which `f` is étale, and
`n = [K(D) : K(C)]`. For every field `Λ` and every étale sheaf `G` of `Λ`-modules on
`f⁻¹(U)`, the rank of `(f|_U)_* G` is `n` times the rank of `G`. -/
def TorsionGenericRankFiniteLowerStarStatement : Prop :=
  ∀ (C D : Scheme.{u}) [IsIntegral C] [IsIntegral D] (f : D ⟶ C) [IsFinite f]
    (U : C.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] [Etale (f ∣_ U)]
    (hgen : f (genericPoint D) = genericPoint C) (Λ : Type (u + 1)) [Field Λ]
    (G : Sheaf (Scheme.smallEtaleTopology (f ⁻¹ᵁ U)) (ModuleCat.{u + 1} Λ)),
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    torsionGenericRank Λ U ((f ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) =
      Module.finrank C.functionField D.functionField * torsionGenericRank Λ (f ⁻¹ᵁ U) G

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Hurwitz formula on open curves with finite coefficients.** Let `f : Y ⟶ X` be a finite
morphism of proper smooth integral curves over a finite field `k`, étale over a nonempty open
`U ⊆ X` with nonempty preimage `V = f⁻¹(U)`, with `n = [K(Y) : K(X)]`, and `Λ` a finite field
whose characteristic differs from that of `k`. Then
`χ_c(V_k̄, Λ) = n · χ_c(U_k̄, Λ) - Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`, the sum over the closed
points of `Y` outside `V`, with `δ_y` the different exponent and `e_y` the ramification index
of `f` at `y`. -/
def TorsionOpenCurveRiemannHurwitzStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (U : X.left.Opens) [Nonempty U] [Nonempty (f.left ⁻¹ᵁ U)]
    [Etale (f.left ∣_ U)] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ ≠ ringChar k →
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    torsionCompactEulerCharacteristic Λ (openOver Y (f.left ⁻¹ᵁ U)).hom
        (constantTorsionSheaf Λ (f.left ⁻¹ᵁ U)) =
      (Module.finrank X.left.functionField Y.left.functionField : ℤ) *
          torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) -
        ∑ᶠ (y : Y.left.finitePoints) (_ : y.1 ∉ f.left ⁻¹ᵁ U),
          (Y.hom.degreeOver y.1 : ℤ) *
            ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Swan conductors of a finite direct image.** Let `f : Y ⟶ X` be a finite morphism of smooth
integral curves over a finite field `k`, étale over a nonempty open `U ⊆ X` with nonempty
preimage `V = f⁻¹(U)`, `Λ` a finite field whose characteristic differs from that of `k`, and
`G` a finite locally constant étale sheaf of `Λ`-modules on `V`, of rank `r`. At every closed
point `z ∉ U` of `X`,
`deg(z) · sw_z((f|_U)_* G) = Σ_{y ↦ z} deg(y) · (sw_y(G) + (δ_y + 1 - e_y) · r)`, the sum over
the closed points `y` of `Y` above `z`, with `δ_y` the different exponent and `e_y` the
ramification index of `f` at `y`. -/
def TorsionPointSwanFiniteLowerStarStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (U : X.left.Opens) [Nonempty U] [Nonempty (f.left ⁻¹ᵁ U)]
    [Etale (f.left ∣_ U)] (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ ≠ ringChar k →
    ∀ (G : Sheaf (Scheme.smallEtaleTopology (f.left ⁻¹ᵁ U)) (ModuleCat.{u + 1} Λ))
      [Scheme.IsFiniteLocallyConstantSheaf G] (z : X.left.finitePoints), z.1 ∉ U →
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    (X.hom.degreeOver z.1 : ℝ) *
        torsionPointSwan Λ U ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) z.1 =
      ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = z.1), (Y.hom.degreeOver y.1 : ℝ) *
        (torsionPointSwan Λ (f.left ⁻¹ᵁ U) G y.1 +
          ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1 : ℤ) *
            torsionGenericRank Λ (f.left ⁻¹ᵁ U) G)

/-- The four inputs of the reduction of `TorsionFinitePushforwardStatement`: compactly supported
cohomology, generic rank and Swan conductors of a finite direct image, and the Hurwitz formula
on open curves. -/
def TorsionFinitePushforwardInputStatement : Prop :=
  TorsionCompactCohomologyFiniteLowerStarStatement.{u} ∧
    TorsionGenericRankFiniteLowerStarStatement.{u} ∧
    TorsionOpenCurveRiemannHurwitzStatement.{u} ∧ TorsionPointSwanFiniteLowerStarStatement.{u}

/-- **The reduction of Raynaud's Lemme 1** (Raynaud 1965, §4, Lemme 1, pp. 133–134): the four
inputs of `TorsionFinitePushforwardInputStatement` imply `TorsionFinitePushforwardStatement`.
Proved by `torsionFinitePushforwardReduction`. -/
def TorsionFinitePushforwardReductionStatement : Prop :=
  TorsionFinitePushforwardInputStatement.{u} → TorsionFinitePushforwardStatement.{u}

end Inputs

section Reduction

set_option synthInstance.maxHeartbeats 400000 in
/-- The compact-support Euler characteristic of a finite direct image, from
`TorsionCompactCohomologyFiniteLowerStarStatement`. -/
theorem torsionCompactEulerCharacteristic_lowerStar
    (hA : TorsionCompactCohomologyFiniteLowerStarStatement.{u}) (k : Type u) [Field k]
    [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (U : X.left.Opens) (Λ : Type (u + 1)) [Field Λ] [Finite Λ]
    (hΛ : ringChar Λ ≠ ringChar k)
    (G : Sheaf (Scheme.smallEtaleTopology (f.left ⁻¹ᵁ U)) (ModuleCat.{u + 1} Λ)) :
    torsionCompactEulerCharacteristic Λ (openOver X U).hom
        ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) =
      torsionCompactEulerCharacteristic Λ (openOver Y (f.left ⁻¹ᵁ U)).hom G := by
  have hw : (f.left ∣_ U) ≫ (openOver X U).hom = (openOver Y (f.left ⁻¹ᵁ U)).hom := by
    simp only [Over.mk_hom, morphismRestrict_ι_assoc, Over.w f]
  unfold torsionCompactEulerCharacteristic
  refine finsum_congr fun i ↦ ?_
  obtain ⟨e⟩ := hA k _ _ _ _ (f.left ∣_ U) hw Λ hΛ G i
  rw [e.toLinearEquiv.finrank_eq]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reduction of `TorsionFinitePushforwardStatement`** to the four inputs of
`TorsionFinitePushforwardInputStatement` (Raynaud 1965, §4, proof of Lemme 1, pp. 133–134). -/
theorem torsionFinitePushforwardStatement_of_inputs
    (h : TorsionFinitePushforwardInputStatement.{u}) :
    TorsionFinitePushforwardStatement.{u} := by
  obtain ⟨hA, hB, hC, hD⟩ := h
  intro k _ _ X Y _ _ _ _ _ _ f _ U _ _ _ Λ _ _ hΛ G _
  have hgen := Scheme.Hom.apply_genericPoint_of_etale_morphismRestrict f.left U
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have hχ := torsionCompactEulerCharacteristic_lowerStar hA k X Y f U Λ hΛ G
  have hrank : torsionGenericRank Λ U ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) =
      Module.finrank X.left.functionField Y.left.functionField *
        torsionGenericRank Λ (f.left ⁻¹ᵁ U) G :=
    hB X.left Y.left f.left U hgen Λ G
  have hc := hC k X Y f U hgen Λ hΛ
  have hsw : ∀ z : X.left.finitePoints, z.1 ∉ U → _ := fun z hz ↦ hD k X Y f U Λ hΛ G z hz
  have hT : {y : Y.left.finitePoints | y.1 ∉ f.left ⁻¹ᵁ U}.Finite :=
    (finite_compl_of_smoothOfRelativeDimension_one Y (f.left ⁻¹ᵁ U)).preimage
      Subtype.val_injective.injOn
  have hmem : ∀ y : Y.left.finitePoints, y ∈ hT.toFinset ↔ y.1 ∉ f.left ⁻¹ᵁ U := fun y ↦ by
    simp
  have hswan : ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U), (X.hom.degreeOver z.1 : ℝ) *
        torsionPointSwan Λ U ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G) z =
      ∑ᶠ (y : Y.left.finitePoints) (_ : y.1 ∉ f.left ⁻¹ᵁ U),
          (Y.hom.degreeOver y.1 : ℝ) * torsionPointSwan Λ (f.left ⁻¹ᵁ U) G y +
        (torsionGenericRank Λ (f.left ⁻¹ᵁ U) G : ℝ) *
          ((∑ᶠ (y : Y.left.finitePoints) (_ : y.1 ∉ f.left ⁻¹ᵁ U), (Y.hom.degreeOver y.1 : ℤ) *
            ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1) : ℤ) :
              ℝ) := by
    rw [finsum_congr fun z ↦ finsum_congr fun hz ↦ hsw z hz, finsum_notMem_finsum_fibre f U,
      finsum_prop_eq_finset_sum _ hmem, finsum_prop_eq_finset_sum _ hmem,
      finsum_prop_eq_finset_sum _ hmem]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  unfold TorsionEulerPoincareFormulaHolds
  rw [hχ, hrank, hswan, hc]
  push_cast
  constructor <;> intro h <;> linarith

/-- Proof of `TorsionFinitePushforwardReductionStatement`. -/
theorem torsionFinitePushforwardReduction : TorsionFinitePushforwardReductionStatement.{u} :=
  torsionFinitePushforwardStatement_of_inputs

end Reduction

end Langlands.Henniart.Laumon
