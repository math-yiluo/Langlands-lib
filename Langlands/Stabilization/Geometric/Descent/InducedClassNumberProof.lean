import Langlands.Stabilization.Geometric.Descent.InducedClassNumber
import Langlands.Stabilization.Geometric.Descent.InducedClassNumberArithmetic
import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology
import Langlands.GroupScheme.Torus.InducedWeilDecompositionProof
import Langlands.GroupScheme.Torus.WeilRestrictionRational
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicSpaceLevelTopologyProof

/-! # Finite class sets for induced tori

This file proves `InducedClassNumberStatement`. The conclusion of the statement for a single group
scheme is `InducedClassNumber.HasFiniteClassRepresentatives`; it transports along isomorphisms of
group schemes (`HasFiniteClassRepresentatives.of_iso`). For a finite family of number fields
`E i` over `F`, the unit group scheme of `∏ᵢ E i` has local points at a finite place `v`
identified with the units of `∏ᵢ F_v ⊗_F E i` (`InducedClassNumber.chart`), and rational points
go to the diagonal units `1 ⊗ a` (`InducedClassNumber.chart_localSection`). The ideal classes
of `InducedClassNumber.familyClasses` take finitely many values, which gives the finite list for
this unit group scheme (`InducedClassNumber.hasFiniteClassRepresentatives_model`). An induced
torus is isomorphic to the Weil restriction of `𝔾ₘ` from such a product
(`inducedTorusWeilDecomposition`), which proves the statement (`inducedClassNumber`).
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global Global.AdelicGroupPoints

namespace InducedClassNumber

open NumberField Langlands.TraceFormula

variable {F : Type u} [Field F] [NumberField F]

/-- The conclusion of `InducedClassNumberStatement` for one group scheme `G`. -/
def HasFiniteClassRepresentatives (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∃ B : Finset (∀ v, PlaceGroupPoints F G v),
    (∀ b ∈ B, ∀ᶠ v in cofinite, b v = 1) ∧
    ∀ z : ∀ v, PlaceGroupPoints F G v, (∀ᶠ v in cofinite, z v = 1) →
      ∃ b ∈ B, ∃ a : rationalPoints G, ∀ v : Langlands.Global.FinitePlace F,
        ∃ U : Subgroup (FinitePlaceGroupPoints F G v),
          IsCompact (U : Set (FinitePlaceGroupPoints F G v)) ∧
          localSection a (.inr v) * b (.inr v) * (z (.inr v))⁻¹ ∈ U

omit [NumberField F] in
theorem affinePointsTarget_inv_hom {G H : GroupScheme (Spec (CommRingCat.of F))} (e : G ≅ H)
    (A : CommAlgCat.{u} (CommRingCat.of F)) (x : G.affinePoints A) :
    H.affinePointsTarget e.inv A (G.affinePointsTarget e.hom A x) = x := by
  change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
  rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- The conclusion transports along isomorphisms of group schemes. -/
theorem HasFiniteClassRepresentatives.of_iso {G H : GroupScheme (Spec (CommRingCat.of F))}
    (e : G ≅ H) (h : HasFiniteClassRepresentatives H) : HasFiniteClassRepresentatives G := by
  classical
  obtain ⟨B, hB, hz⟩ := h
  let toG : (∀ v, PlaceGroupPoints F H v) → ∀ v, PlaceGroupPoints F G v :=
    fun b v => H.affinePointsTarget e.inv (placeCompletion F v) (b v)
  let toH : (∀ v, PlaceGroupPoints F G v) → ∀ v, PlaceGroupPoints F H v :=
    fun z v => G.affinePointsTarget e.hom (placeCompletion F v) (z v)
  refine ⟨B.image toG, ?_, ?_⟩
  · intro b hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact (hB b' hb').mono fun v h => by simp only [toG, h, map_one]
  · intro z hzf
    obtain ⟨b, hb, a, ha⟩ := hz (toH z) (hzf.mono fun v h => by simp only [toH, h, map_one])
    refine ⟨toG b, Finset.mem_image_of_mem _ hb, rationalPoints.map e.inv a, fun v => ?_⟩
    obtain ⟨U, hU, hmem⟩ := ha v
    refine ⟨U.map (H.affinePointsTarget e.inv (placeCompletion F (.inr v))),
      hU.image (H.continuous_affinePointsTarget (placeCompletion F (.inr v)) e.inv), ?_⟩
    have key : H.affinePointsTarget e.inv (placeCompletion F (.inr v))
        (localSection a (.inr v) * b (.inr v) * (toH z (.inr v))⁻¹) =
        localSection (rationalPoints.map e.inv a) (.inr v) * toG b (.inr v) * (z (.inr v))⁻¹ := by
      rw [map_mul, map_mul, map_inv, ← localSection_map]
      simp only [toG, toH, affinePointsTarget_inv_hom]
    exact ⟨_, hmem, key⟩

section Model

variable {n : ℕ} (E : Fin n → Type u) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  [∀ i, Algebra F (E i)] [∀ i, FiniteDimensional F (E i)]

/-- The chosen basis of the product of the fields `E i`. -/
abbrev modelBasis : @Module.Basis (Fin (Module.finrank F (∀ i, E i))) F (∀ i, E i) _ _
    Algebra.toModule :=
  Module.finBasis F (∀ i, E i)

/-- The unit group scheme of the product of the fields `E i`. -/
abbrev Model : GroupScheme (Spec (CommRingCat.of F)) :=
  FiniteAlgebraUnits.groupScheme (modelBasis (F := F) E)

local instance (v : Langlands.Global.FinitePlace F) :
    LocallyCompactSpace (FiniteCompletion F v) :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace F v

local instance (v : Langlands.Global.FinitePlace F) :
    SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

local instance (v : Langlands.Global.FinitePlace F) (i : Fin n) :
    Algebra (FiniteCompletion F v) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
  LocalBaseChangeAlgebra.algebra F (E i) (.inr v)

local instance (v : Langlands.Global.FinitePlace F) (i : Fin n) :
    Module.Finite (FiniteCompletion F v) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
  LocalBaseChangeAlgebra.moduleFinite F (E i) (.inr v)

local instance (v : Langlands.Global.FinitePlace F) (i : Fin n) :
    IsModuleTopology (FiniteCompletion F v) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
  LocalBaseChangeAlgebra.isModuleTopology F (E i) (.inr v)

local instance (v : Langlands.Global.FinitePlace F) (i : Fin n) :
    Module.Free (FiniteCompletion F v) (LocalBaseChangeAlgebra F (E i) (.inr v)) :=
  Module.Free.of_basis ((Module.finBasis F (E i)).baseChange (FiniteCompletion F v))

/-- The identification `F_v ⊗_F ∏ᵢ E i ≃ ∏ᵢ F_v ⊗_F E i`. -/
def tensorPi (v : Langlands.Global.FinitePlace F) :
    FiniteCompletion F v ⊗[F] (∀ i, E i) ≃ₐ[FiniteCompletion F v] LocalAlgebra E v :=
  Algebra.TensorProduct.piRight F (FiniteCompletion F v) (FiniteCompletion F v) E

/-- The chart of the local points of the model at a finite place `v` onto the units of
`∏ᵢ F_v ⊗_F E i`. -/
def chart (v : Langlands.Global.FinitePlace F) :
    FinitePlaceGroupPoints F (Model E) v ≃ₜ* (LocalAlgebra E v)ˣ :=
  (FiniteAlgebraUnits.pointChartHomeomorph (modelBasis E) (FiniteCompletion F v) (tensorPi E v) :)

/-- The rational point of the model given by a unit of `∏ᵢ E i`. -/
def rationalPoint (a : (∀ i, E i)ˣ) : rationalPoints (Model (F := F) E) :=
  (FiniteAlgebraUnits.rationalPointsEquiv (modelBasis E)).symm a

omit [∀ i, NumberField (E i)] in
/-- The local component at `v` of a rational point is the unit `1 ⊗ a`. -/
theorem chart_localSection (v : Langlands.Global.FinitePlace F) (a : (∀ i, E i)ˣ) :
    chart E v (localSection (rationalPoint (F := F) E a) (.inr v)) = localUnits E v a := by
  let x := rationalPoint (F := F) E a
  let y := (GaloisPointComparison.rationalCoeffEquiv F (Model E) x :)
  have hya : Algebra.TensorProduct.lid F (∀ i, E i)
      (FiniteAlgebraUnits.affinePointsEquiv (modelBasis E) (CommAlgCat.of (CommRingCat.of F) F) y :
        F ⊗[F] (∀ i, E i)) = a :=
    congrArg Units.val ((FiniteAlgebraUnits.rationalPointsEquiv (modelBasis E)).apply_symm_apply a)
  have hw : (FiniteAlgebraUnits.affinePointsEquiv (modelBasis E)
      (CommAlgCat.of (CommRingCat.of F) F) y : F ⊗[F] (∀ i, E i)) = 1 ⊗ₜ (a : ∀ i, E i) := by
    rw [← (Algebra.TensorProduct.lid F (∀ i, E i)).symm_apply_apply
      (FiniteAlgebraUnits.affinePointsEquiv (modelBasis E) _ y : F ⊗[F] (∀ i, E i)), hya]
    rfl
  have hloc : (localSection x (.inr v) : FinitePlaceGroupPoints F (Model E) v) =
      (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Algebra.ofId F (FiniteCompletion F v)) :
        CommAlgCat.of (CommRingCat.of F) F ⟶
          CommAlgCat.of (CommRingCat.of F) (FiniteCompletion F v)).op ≫ y := by
    change (algSpec _).map _ ≫ ((algSpec _).map _ ≫ y) = _
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
    congr 2
  apply Units.ext
  change tensorPi E v (FiniteAlgebraUnits.affinePointsEquiv (modelBasis E)
    (CommAlgCat.of (CommRingCat.of F) (FiniteCompletion F v)) (localSection x (.inr v)) :
      FiniteCompletion F v ⊗[F] (∀ i, E i)) = _
  rw [hloc, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  change tensorPi E v (Algebra.TensorProduct.map _ (AlgHom.id F _)
    (FiniteAlgebraUnits.affinePointsEquiv (modelBasis E) _ y : F ⊗[F] (∀ i, E i))) = _
  rw [hw, Algebra.TensorProduct.map_tmul, map_one]
  funext i
  simp only [tensorPi]
  rfl

/-- The model has a finite set of class representatives, by the finiteness of class groups. -/
theorem hasFiniteClassRepresentatives_model :
    HasFiniteClassRepresentatives (Model (F := F) E) := by
  classical
  let fam : (∀ w, PlaceGroupPoints F (Model (F := F) E) w) →
      ∀ v : Langlands.Global.FinitePlace F, (LocalAlgebra E v)ˣ :=
    fun z v => chart E v (z (.inr v))
  have hfam : ∀ z : ∀ w, PlaceGroupPoints F (Model (F := F) E) w,
      (∀ᶠ w in cofinite, z w = 1) → ∀ᶠ v in cofinite, fam z v = 1 := fun z hz =>
    (Sum.inr_injective.tendsto_cofinite.eventually hz).mono fun v h => by
      change chart E v (z (.inr v)) = 1
      rw [h]
      exact map_one (chart E v)
  let κ : (∀ w, PlaceGroupPoints F (Model (F := F) E) w) → ∀ i, ClassGroup (𝓞 (E i)) := fun z =>
    if hz : ∀ᶠ w in cofinite, z w = 1 then familyClasses E (fam z) (hfam z hz) else 1
  have key : ∀ b z : ∀ w, PlaceGroupPoints F (Model (F := F) E) w,
      (∀ᶠ w in cofinite, b w = 1) → (∀ᶠ w in cofinite, z w = 1) → κ b = κ z →
      ∃ a : rationalPoints (Model (F := F) E), ∀ v : Langlands.Global.FinitePlace F,
        ∃ U : Subgroup (FinitePlaceGroupPoints F (Model (F := F) E) v),
          IsCompact (U : Set (FinitePlaceGroupPoints F (Model (F := F) E) v)) ∧
          localSection a (.inr v) * b (.inr v) * (z (.inr v))⁻¹ ∈ U := by
    intro b z hb hz hκ
    simp only [κ, hb, hz, ↓reduceDIte] at hκ
    obtain ⟨a, ha⟩ := exists_mem_integralUnits E (fam b) (fam z) (hfam b hb) (hfam z hz) hκ
    refine ⟨rationalPoint (F := F) E a, fun v =>
      ⟨(integralUnits E v).comap (chart E v).toMulEquiv.toMonoidHom, ?_, ?_⟩⟩
    · exact (chart E v).toHomeomorph.isCompact_preimage.mpr (isCompact_integralUnits E v)
    · change chart E v ((localSection (rationalPoint (F := F) E a) (.inr v) :
        FinitePlaceGroupPoints F (Model (F := F) E) v) * b (.inr v) * (z (.inr v))⁻¹) ∈
          integralUnits E v
      rw [map_mul, map_mul, map_inv, chart_localSection]
      exact ha v
  exact exists_finset_of_finite_classes _ κ _ key

end Model

end InducedClassNumber

open InducedClassNumber in
set_option backward.isDefEq.respectTransparency.types false in
/-- Finite class representatives exist for every induced torus over a number field. -/
theorem inducedClassNumber : InducedClassNumberStatement.{u} := by
  intro F _ _ Z hZ
  obtain ⟨L, hL, hA, hF, hG, hs, hb⟩ := hZ
  let := hL
  let := hA
  let := hF
  let := hG
  obtain ⟨n, E, ⟨e⟩⟩ :=
    inducedTorusWeilDecomposition F L Z hs ⟨L, hL, hA, hF, hG, hs, hb⟩
  have : NumberField L := NumberField.of_module_finite F L
  let : Algebra F (∀ i, E i) :=
    @Pi.algebra _ _ (fun i => E i) _ _ (fun i => (E i).algebra)
  let eGroup : Z.toGrp ≅ _ :=
    { hom := e.hom.toMul
      inv := CommGroupScheme.groupHom e.inv
      hom_inv_id := congrArg Additive.toMul e.hom_inv_id
      inv_hom_id := congrArg Additive.toMul e.inv_hom_id }
  exact (@hasFiniteClassRepresentatives_model F _ _ n (fun i => E i) _ _
    (fun i => (E i).algebra) _).of_iso
      (eGroup ≪≫ WeilGmRational.unitsIso (modelBasis (F := F) fun i => E i))

end Langlands.Stabilization.Geometric.Descent
