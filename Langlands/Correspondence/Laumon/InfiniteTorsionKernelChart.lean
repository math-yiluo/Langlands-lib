import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.AlgebraicGeometry.ArtinSchreierInfinityOrigin

/-!
# The torsion Fourier kernel on the chart at infinity

The torsion kernel `infiniteFourierTorsionKernel k T ψ` of
`Langlands.Correspondence.Laumon.KernelAcyclicity` is the extension by zero along
`A × A' ↪ 𝔸¹_{D'}` of the Artin–Schreier sheaf of the pairing `x y`. Here `D' = ℙ¹_k` and
`A' ⊆ D'` is the affine chart `t ↦ [t : 1]`. Let `w : Y₀ ⟶ 𝔸¹_k` be a morphism to the chart at
infinity `z ↦ [1 : z]` of `ℙ¹_k`. This file identifies the pullback of the kernel to `𝔸¹_{Y₀}`
with the sheaf `j_! ℒ_ψ(x / z)` of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel`,
for the function `z = w^* z` on `Y₀`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

lemma AffineSpace.opensRange_map {n : Type u} {S T : Scheme.{u}} (f : S ⟶ T)
    [IsOpenImmersion f] :
    (AffineSpace.map n f).opensRange = (𝔸(n; T) ↘ T) ⁻¹ᵁ f.opensRange := by
  have h := Scheme.Hom.opensRange_pullbackFst f (𝔸(n; T) ↘ T)
  rw [← Scheme.Hom.opensRange_comp_of_isIso
    (AffineSpace.isPullback_map (n := n) f).isoPullback.hom (pullback.fst _ _)] at h
  simpa only [(AffineSpace.isPullback_map (n := n) f).isoPullback_hom_fst] using h

section Chart

variable (k : Type u) [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The open immersion `A × A' ↪ 𝔸¹_{ℙ¹_k}`, `(x, y) ↦ (x, [y : 1])`. -/
abbrev fourierPlaneChartOpen :
    pullback (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) ⟶
      𝔸(PUnit.{u + 1}; ProjectiveLine (Spec (.of k))) :=
  (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (𝔸¹[k] ↘ Spec (.of k))).isoPullback.inv ≫
    AffineSpace.map PUnit.{u + 1} (ProjectiveLine.affineChart (Spec (.of k)))

instance : IsOpenImmersion (fourierPlaneChartOpen k) := IsOpenImmersion.comp _ _

omit [Fintype k] in
@[reassoc]
lemma fourierPlaneChartOpen_fst :
    (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (𝔸¹[k] ↘ Spec (.of k))).isoPullback.inv ≫
        AffineSpace.map PUnit.{u + 1} (𝔸¹[k] ↘ Spec (.of k)) =
      pullback.fst (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) :=
  IsPullback.isoPullback_inv_fst _

omit [Fintype k] in
@[reassoc]
lemma fourierPlaneChartOpen_snd :
    (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (𝔸¹[k] ↘ Spec (.of k))).isoPullback.inv ≫
      𝔸(PUnit.{u + 1}; 𝔸¹[k]) ↘ 𝔸¹[k] =
      pullback.snd (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) :=
  IsPullback.isoPullback_inv_snd _

variable {k} {Y₀ : Scheme.{u}} (w : Y₀ ⟶ 𝔸¹[k])

/-- The morphism `𝔸¹_{Y₀} ⟶ 𝔸¹_{ℙ¹_k}` induced by `w` followed by the chart at infinity. -/
abbrev infinityChartMap : 𝔸(PUnit.{u + 1}; Y₀) ⟶ 𝔸(PUnit.{u + 1}; ProjectiveLine (Spec (.of k))) :=
  AffineSpace.map PUnit.{u + 1} (w ≫ ProjectiveLine.infinityChart (Spec (.of k)))

/-- The function `z = w^* z` on `Y₀`. -/
abbrev infinityChartCoord : Γ(Y₀, ⊤) := w.appTop (lineCoord k)

/-- The structure morphism `Y₀ ⟶ Spec k` through `w`. -/
abbrev infinityChartBase : Y₀ ⟶ Spec (.of k) := w ≫ 𝔸¹[k] ↘ Spec (.of k)

omit [Fintype k] in
/-- The preimage of `A × A'` is the open `V = D(z)`. -/
lemma infinityChartMap_preimage :
    infinityChartMap w ⁻¹ᵁ (fourierPlaneChartOpen k).opensRange =
      infinityKernelOpen (infinityChartCoord w) := by
  rw [Scheme.Hom.opensRange_comp_of_isIso, AffineSpace.opensRange_map, ← Scheme.Hom.comp_preimage,
    AffineSpace.map_over, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    ProjectiveLine.infinityChart_preimage_opensRange_affineChart, Scheme.preimage_basicOpen_top,
    Scheme.preimage_basicOpen_top]

/-- The point `(x, 1 / z) : V ⟶ A × A'`. -/
def infinityChartPlanePoint :
    (infinityKernelOpen (infinityChartCoord w)).toScheme ⟶
      pullback (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) :=
  pullback.lift
    (AffineSpace.homOfVector ((infinityKernelOpen (infinityChartCoord w)).ι ≫
      𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ infinityChartBase w)
      fun _ ↦ (infinityKernelOpen (infinityChartCoord w)).ι.appTop (relCoord Y₀))
    (AffineSpace.homOfVector ((infinityKernelOpen (infinityChartCoord w)).ι ≫
      𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ infinityChartBase w)
      fun _ ↦ Ring.inverse ((infinityKernelOpen (infinityChartCoord w)).ι.appTop
        (relPull (infinityChartCoord w))))
    (by rw [AffineSpace.homOfVector_over, AffineSpace.homOfVector_over])

omit [Fintype k] in
lemma fourierPlaneChartOpen_appTop_coord :
    (fourierPlaneChartOpen k).appTop (AffineSpace.coord _ PUnit.unit) =
      (pullback.fst (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k))).appTop (lineCoord k) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
    ← AffineSpace.map_appTop_coord (n := PUnit.{u + 1}) (𝔸¹[k] ↘ Spec (.of k)),
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, fourierPlaneChartOpen_fst]

omit [Fintype k] in
/-- The point `1 / z` of the affine chart is the point `z` of the chart at infinity. -/
lemma infinityChartPlanePoint_snd_affineChart :
    infinityChartPlanePoint w ≫ pullback.snd _ _ ≫ ProjectiveLine.affineChart (Spec (.of k)) =
      (infinityKernelOpen (infinityChartCoord w)).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ w ≫
        ProjectiveLine.infinityChart (Spec (.of k)) := by
  have hz := isUnit_comp_infinityKernelOpen_ι_appTop (infinityChartCoord w)
    (𝟙 (infinityKernelOpen (infinityChartCoord w)).toScheme)
  rw [Category.id_comp, ← appTop_relPull] at hz
  rw [infinityChartPlanePoint, pullback.lift_snd_assoc]
  have e := ProjectiveLine.homOfVector_comp_affineChart_eq
    ((infinityKernelOpen (infinityChartCoord w)).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫
      infinityChartBase w) hz.unit⁻¹
  rw [inv_inv, IsUnit.unit_spec, ← Ring.inverse_of_isUnit hz] at e
  rw [e]
  have e₂ : (AffineSpace.homOfVector ((infinityKernelOpen (infinityChartCoord w)).ι ≫
      𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ infinityChartBase w) fun _ : PUnit.{u + 1} ↦
        (infinityKernelOpen (infinityChartCoord w)).ι.appTop (relPull (infinityChartCoord w))) =
      (infinityKernelOpen (infinityChartCoord w)).ι ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ w := by
    refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
    · simp only [AffineSpace.homOfVector_over, Category.assoc]
    · rw [AffineSpace.homOfVector_appTop_coord]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, relPull]
  rw [e₂, Category.assoc, Category.assoc]

omit [Fintype k] in
lemma infinityChartPlanePoint_comm :
    (infinityKernelOpen (infinityChartCoord w)).ι ≫ infinityChartMap w =
      infinityChartPlanePoint w ≫ fourierPlaneChartOpen k := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · simp only [Category.assoc, AffineSpace.map_over, fourierPlaneChartOpen,
      fourierPlaneChartOpen_snd_assoc, infinityChartPlanePoint_snd_affineChart]
  · have h1 : ((infinityKernelOpen (infinityChartCoord w)).ι ≫ infinityChartMap w).appTop
        (AffineSpace.coord _ PUnit.unit) =
        (infinityKernelOpen (infinityChartCoord w)).ι.appTop (relCoord Y₀) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    have h2 : (infinityChartPlanePoint w ≫ fourierPlaneChartOpen k).appTop
        (AffineSpace.coord _ PUnit.unit) =
        (infinityKernelOpen (infinityChartCoord w)).ι.appTop (relCoord Y₀) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, fourierPlaneChartOpen_appTop_coord,
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, infinityChartPlanePoint,
        pullback.lift_fst, AffineSpace.homOfVector_appTop_coord]
    rw [h1, h2]

omit [Fintype k] in
/-- `V = D(z)` is the base change of `A × A' ↪ 𝔸¹_{ℙ¹_k}` along the chart at infinity. -/
lemma isPullback_infinityChartPlanePoint :
    IsPullback (infinityChartPlanePoint w) (infinityKernelOpen (infinityChartCoord w)).ι
      (fourierPlaneChartOpen k) (infinityChartMap w) :=
  IsOpenImmersion.isPullback _ _ _ _ (infinityChartPlanePoint_comm w)
    (by rw [infinityChartMap_preimage, Scheme.Opens.opensRange_ι])

end Chart

section Sheaf

variable {k : Type u} [Field k] [Fintype k] {Y₀ : Scheme.{u}}

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

variable (k) in
/-- The pairing `x y` on `A × A'`, as a point of `𝔸¹_k`. -/
abbrev fourierPairingPoint : pullback (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) ⟶ 𝔸¹[k] :=
  AffineSpace.homOfVector (pullback.fst _ _ ≫ 𝔸¹[k] ↘ Spec (.of k))
    fun _ ↦ AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k))

variable (w : Y₀ ⟶ 𝔸¹[k])

omit [Fintype k] in
/-- On `V`, the pairing `x y` is `x / z`. -/
lemma infinityChartPlanePoint_pairing :
    infinityChartPlanePoint w ≫ fourierPairingPoint k =
      infinityKernelPoint (infinityChartBase w) (infinityChartCoord w) := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · rw [Category.assoc, AffineSpace.homOfVector_over, infinityKernelPoint_over,
      infinityChartPlanePoint, pullback.lift_fst_assoc, AffineSpace.homOfVector_over]
  · have h₁ : (infinityChartPlanePoint w).appTop
        ((pullback.fst (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k))).appTop
          (AffineSpace.coord _ PUnit.unit)) =
        (infinityKernelOpen (infinityChartCoord w)).ι.appTop (relCoord Y₀) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, infinityChartPlanePoint,
        pullback.lift_fst, AffineSpace.homOfVector_appTop_coord]
    have h₂ : (infinityChartPlanePoint w).appTop
        ((pullback.snd (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k))).appTop
          (AffineSpace.coord _ PUnit.unit)) =
        Ring.inverse ((infinityKernelOpen (infinityChartCoord w)).ι.appTop
          (relPull (infinityChartCoord w))) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, infinityChartPlanePoint,
        pullback.lift_snd, AffineSpace.homOfVector_appTop_coord]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
      AffineSpace.stdPairing, Fintype.sum_unique, map_mul, h₁, h₂, infinityKernelPoint,
      AffineSpace.homOfVector_appTop_coord]

variable {T : Type (u + 1)} [CommRing T] [Invertible (Fintype.card k : T)]

/-- **The torsion kernel on the chart at infinity.** The pullback of the torsion Fourier kernel
along `𝔸¹_{Y₀} ⟶ 𝔸¹_{ℙ¹_k}`, induced by a morphism `w` to the chart at infinity, is the sheaf
`j_! ℒ_ψ(x / z)` for `z = w^* z`. -/
theorem nonempty_iso_upperStar_infiniteFourierTorsionKernel (ψ : AddChar k T) :
    Nonempty ((infinityChartMap w)^*[ModuleCat.{u + 1} T].obj
        (Langlands.Henniart.Laumon.infiniteFourierTorsionKernel k T ψ) ≅
      infinityKernelSheaf (infinityChartBase w) (infinityChartCoord w) ψ) := by
  let L := (fourierPairingPoint k)^*[ModuleCat.{u + 1} T].obj (artinSchreierSheaf ψ)
  have e : Langlands.Henniart.Laumon.infiniteFourierTorsionKernel k T ψ =
      (fourierPlaneChartOpen k)_!open[ModuleCat.{u + 1} T].obj L := rfl
  rw [e]
  exact ⟨(lowerShriekBaseChangeIso (isPullback_infinityChartPlanePoint w) L).symm ≪≫
    ((infinityKernelOpen (infinityChartCoord w)).ι)_!open[ModuleCat.{u + 1} T].mapIso
      (((Etale.upperStarComp (ModuleCat.{u + 1} T) (infinityChartPlanePoint w)
          (fourierPairingPoint k)).app _).symm ≪≫
        upperStarIsoOfEq (infinityChartPlanePoint_pairing w) _)⟩

end Sheaf

end Langlands.AlgebraicGeometry
