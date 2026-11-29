import Langlands.GroupScheme.DivisorialTranslationTransport
import Langlands.AlgebraicGeometry.IntegralFiberGenericPoint

/-! # Invariance of the divisor in a transported translation model -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GroupTranslationChart Langlands.AlgebraicGeometry
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

set_option backward.isDefEq.respectTransparency false

section Products

variable {S : Scheme.{u}}

private theorem isPullback_tensor_right {U V : Over S} (f : U ⟶ V) (A : Over S) :
    IsPullback (𝟙 A ⊗ₘ f).left (snd A U).left (snd A V).left f.left := by
  have h : IsPullback (𝟙 A ⊗ₘ f) (snd A U) (snd A V) f := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c ↦ lift (c.fst ≫ fst A V) c.snd) ?_ ?_ ?_⟩⟩
    · intro c
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [Category.assoc, tensorHom_snd, lift_snd_assoc] using c.condition.symm
    · intro c
      exact lift_snd _ _
    · intro c m hm hn
      apply CartesianMonoidalCategory.hom_ext
      · have hs := congrArg (fun a ↦ a ≫ fst A V) hm
        simpa only [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst] using hs
      · simpa using hn
  exact h.map (Over.forget S)

private def translateTriple (G : GroupScheme S) (Y : Over S) :
    G.X ⊗ (G.X ⊗ Y) ⟶ G.X ⊗ Y :=
  lift (fst G.X (G.X ⊗ Y) * (snd G.X (G.X ⊗ Y) ≫ fst G.X Y))
    (snd G.X (G.X ⊗ Y) ≫ snd G.X Y)

private theorem translateTriple_snd (G : GroupScheme S) (Y : Over S) :
    translateTriple G Y ≫ snd G.X Y = snd G.X (G.X ⊗ Y) ≫ snd G.X Y :=
  lift_snd _ _

private def invertTriple (G : GroupScheme S) (Y : Over S) :
    G.X ⊗ (G.X ⊗ Y) ⟶ G.X ⊗ (G.X ⊗ Y) :=
  lift (fst G.X (G.X ⊗ Y))⁻¹ (translateTriple G Y)

private theorem invertTriple_involutive (G : GroupScheme S) (Y : Over S) :
    invertTriple G Y ≫ invertTriple G Y = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [invertTriple, GrpObj.comp_inv]
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [invertTriple, translateTriple, GrpObj.comp_inv, MonObj.comp_mul]

end Products

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
  [Smooth G.X.hom] [ConnectedSpace G.X.left]

theorem modelProjection_geometricallyIntegral (X : Over (Spec (CommRingCat.of k))) :
    GeometricallyIntegral (snd G.X X).left := by
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  exact geometricallyIntegral_of_smooth_geometricallyConnected (pullback.snd G.X.hom X.hom)

variable {G} {Y Z : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left] [IsIntegral Z.left]
  [Z.left.IsSeparated] (A : GroupTranslationChart G Y) (B : GroupTranslationChart G Z)

/-- Pair the inverse group coordinate with the value of translation. -/
def inverseTranslationPair : B.domainOver B ⟶ G.X ⊗ Z :=
  lift (B.domainInclusion B ≫ fst G.X Z)⁻¹ (B.actionHom B)

set_option maxHeartbeats 1000000 in
theorem action_defined_above_height_one [IsProper Z.hom] (z : Z.left)
    (hn : IsIntegrallyClosed (Z.left.presheaf.stalk z))
    (hdim : ringKrullDim (Z.left.presheaf.stalk z) = 1) :
    let : GeometricallyIntegral (snd G.X Z).left := modelProjection_geometricallyIntegral G Z
    fiberGenericPoint (snd G.X Z).left z ∈ (B.maximalTranslation B).domain := by
  intro _
  let F := G.X ⊗ Z
  let π := (snd G.X Z).left
  let ξ := fiberGenericPoint π z
  have : Smooth π := inferInstanceAs (Smooth (pullback.snd G.X.hom Z.hom))
  have : IsIntegral F.left := modelProduct_integral G Z
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsLocallyNoetherian F.left := LocallyOfFiniteType.isLocallyNoetherian π
  have hDVR : IsDiscreteValuationRing (Z.left.presheaf.stalk (π ξ)) := by
    rw [fiberGenericPoint_image]
    exact isDiscreteValuationRing_stalk_of_normal_height_one z hn hdim
  have hf : IsField ((π.fiber (π ξ)).presheaf.stalk (π.asFiber ξ)) := by
    rw [asFiber_eq_genericPoint]
    exact (inferInstance : Field (π.fiber (π ξ)).functionField).toIsField
  have := isDiscreteValuationRing_stalk_of_flat_fibre_field π ξ hDVR hf
  exact rationalMap_mem_domain_of_proper_of_valuationRing F.hom Z.hom (B.translation B)
    (B.translation_over B) ξ inferInstance

/-- The maximum domain and the pair consisting of inverse group coordinate
and translation value both contain the generic point over a height-one
point of the model, with that pair taking the generic point to itself. -/
def TranslationDivisorInvariant : Prop :=
  let : GeometricallyIntegral (snd G.X Z).left := modelProjection_geometricallyIntegral G Z
  ∃ (z : Z.left) (u : (B.domainOver B).left),
    ringKrullDim (Z.left.presheaf.stalk z) = 1 ∧
    (B.domainInclusion B).left u = fiberGenericPoint (snd G.X Z).left z ∧
    (inverseTranslationPair B).left u = fiberGenericPoint (snd G.X Z).left z

set_option maxHeartbeats 4500000 in
theorem divisorialTranslation_invariant (d : DivisorialTranslationData G A) :
    TranslationDivisorInvariant d.chart := by
  let B := d.chart
  let Z := d.target
  let Y₁ := G.X ⊗ Y
  let Z₁ := G.X ⊗ Z
  let T₀ := A.domainOver B
  let i := A.domainInclusion B
  let a := A.actionHom B
  let P := G.X ⊗ Y₁
  let Q := G.X ⊗ T₀
  let j : Q ⟶ P := 𝟙 G.X ⊗ₘ i
  let β : Q ⟶ Z₁ := 𝟙 G.X ⊗ₘ a
  let q := (snd G.X T₀).left
  let p := (snd G.X Y₁).left
  let π := (snd G.X Y).left
  let ρ := (snd G.X Z).left
  let x := i.left d.point
  let z := a.left d.point
  have : GeometricallyIntegral q := modelProjection_geometricallyIntegral G T₀
  have : GeometricallyIntegral p := modelProjection_geometricallyIntegral G Y₁
  have : GeometricallyIntegral π := modelProjection_geometricallyIntegral G Y
  have : GeometricallyIntegral ρ := modelProjection_geometricallyIntegral G Z
  have : GeometricallyConnected G.X.hom := group_geometricallyConnected G
  have : GeometricallyConnected p := inferInstanceAs
    (GeometricallyConnected (pullback.snd G.X.hom Y₁.hom))
  have : GeometricallyConnected π := inferInstanceAs
    (GeometricallyConnected (pullback.snd G.X.hom Y.hom))
  have : Smooth p := inferInstanceAs (Smooth (pullback.snd G.X.hom Y₁.hom))
  have : Smooth π := inferInstanceAs (Smooth (pullback.snd G.X.hom Y.hom))
  have : GeometricallyConnected (p ≫ π) := GeometricallyConnected.comp p π
  have : GeometricallyIntegral (p ≫ π) := geometricallyIntegral_of_smooth_geometricallyConnected _
  have : IsIntegral Y₁.left := modelProduct_integral G Y
  have : IsDiscreteValuationRing (Y₁.left.presheaf.stalk x) := d.source_dvr
  let w := fiberGenericPoint q d.point
  let ξ := fiberGenericPoint ρ z
  have hwβ : β.left w = ξ := map_fiberGenericPoint_of_isPullback (isPullback_tensor_right a G.X) _
  have hwj : j.left w = fiberGenericPoint p x :=
    map_fiberGenericPoint_of_isPullback (isPullback_tensor_right i G.X) _
  have hgen : ∀ v : Y₁.left, v ⤳ x → π v = π x → v = x :=
    fun v hv he ↦ eq_of_specializes_dvr_same_fiber π x v hv d.source_over_nongeneric he
  have hwgen : j.left w = fiberGenericPoint (p ≫ π) (π x) :=
    hwj.trans (fiberGenericPoint_comp p π x hgen).symm
  let m := translateTriple G Y
  let σ := invertTriple G Y
  have hσ : σ.left ≫ p ≫ π = p ≫ π := by
    change (σ ≫ snd G.X Y₁ ≫ snd G.X Y).left = _
    rw [← Category.assoc, show σ ≫ snd G.X Y₁ = m from lift_snd _ _, translateTriple_snd]
    rfl
  have hσw : σ.left (j.left w) = j.left w := by
    rw [hwgen]
    exact map_fiberGenericPoint σ.left (𝟙 Y.left)
      (show σ.left ≫ (p ≫ π) = (p ≫ π) ≫ 𝟙 Y.left by rw [Category.comp_id, hσ]) (π x)
      (fun b hb ↦ by
        have he : σ.left (σ.left b) = b :=
          congrArg (fun f : P ⟶ P ↦ f.left b) (invertTriple_involutive G Y)
        refine ⟨σ.left b, ?_, he⟩
        change (σ.left ≫ p ≫ π) b = π x
        rw [hσ]
        exact hb)
  have hξ : ξ ∈ (B.maximalTranslation B).domain :=
    action_defined_above_height_one B z (d.normal z) d.image_height_one
  let R := Over.mk (Q.left.fromSpecResidueField w ≫ Q.hom)
  let t : R ⟶ Q := Over.homMk (Q.left.fromSpecResidueField w) rfl
  let s : R.left := IsLocalRing.closedPoint (Q.left.residueField w)
  have ht (s' : R.left) : t.left s' = w := Scheme.fromSpecResidueField_apply _ _
  let g := t ≫ fst G.X T₀
  let u₁ := t ≫ snd G.X T₀
  let h := u₁ ≫ i ≫ fst G.X Y
  let y := u₁ ≫ i ≫ snd G.X Y
  have hjf : j ≫ fst G.X Y₁ = fst G.X T₀ := by
    simp only [j, tensorHom_fst, Category.comp_id]
  have hjs : j ≫ snd G.X Y₁ = snd G.X T₀ ≫ i := by
    simp only [j, tensorHom_snd]
  have hβf : β ≫ fst G.X Z = fst G.X T₀ := by
    simp only [β, tensorHom_fst, Category.comp_id]
  have hβs : β ≫ snd G.X Z = snd G.X T₀ ≫ a := by
    simp only [β, tensorHom_snd]
  have hu₁ : u₁ ≫ i = lift h y := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [h, y]
  let u₂ := liftOver (B.domainInclusion B) (t ≫ β) (by
    rintro _ ⟨r, rfl⟩
    change β.left (t.left r) ∈ Set.range (B.maximalTranslation B).domain.ι
    rw [ht, hwβ, Scheme.Opens.range_ι]
    exact hξ)
  have hu₂ : u₂ ≫ B.domainInclusion B = t ≫ β := liftOver_fac _ _ _
  have hu₂' : u₂ ≫ B.domainInclusion B = lift g (u₁ ≫ a) := by
    rw [hu₂]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, hβf]
    · rw [lift_snd, Category.assoc, hβs]
      exact (Category.assoc _ _ _).symm
  have hu₂s : (B.domainInclusion B).left (u₂.left s) = ξ :=
    (congrArg (fun f : R ⟶ Z₁ ↦ f.left s) hu₂).trans ((congrArg β.left (ht s)).trans hwβ)
  have hOpen : IsOpenImmersion j.left :=
    DenseGroupMultiplication.isOpenImmersion_tensorHom (𝟙 G.X) i
  let r := liftOver j (t ≫ j ≫ σ) (by
    rintro _ ⟨s', rfl⟩
    change σ.left (j.left (t.left s')) ∈ Set.range j.left
    rw [ht, hσw]
    exact ⟨w, rfl⟩)
  have hr : r ≫ j = t ≫ j ≫ σ := liftOver_fac _ _ _
  have hrs : r.left s = w := by
    apply j.left.isOpenEmbedding.injective
    exact (congrArg (fun f : R ⟶ P ↦ f.left s) hr).trans
      ((congrArg (fun v ↦ σ.left (j.left v)) (ht s)).trans hσw)
  let u₃ := r ≫ snd G.X T₀
  have hu₃ : u₃ ≫ i = lift (g * h) y := by
    have hh : u₃ ≫ i = (r ≫ j) ≫ snd G.X Y₁ := by
      simp only [u₃, Category.assoc, hjs]
    rw [hh, hr]
    simp only [Category.assoc, show σ ≫ snd G.X Y₁ = m from lift_snd _ _]
    simp only [m, translateTriple, comp_lift, MonObj.comp_mul, g, h, y, u₁]
    have hf : j ≫ fst G.X (G.X ⊗ Y) = fst G.X T₀ := hjf
    have hs : j ≫ snd G.X (G.X ⊗ Y) = snd G.X T₀ ≫ i := hjs
    simp only [Category.assoc, hf, reassoc_of% hs]
  have hcomp := action_mul_of_defined A B B g h y u₁ u₂ u₃ hu₁ hu₂' hu₃
  have hb : u₂ ≫ inverseTranslationPair B = r ≫ β := by
    apply CartesianMonoidalCategory.hom_ext
    · have hh : r ≫ fst G.X T₀ = g⁻¹ := by
        calc
          _ = (r ≫ j) ≫ fst G.X Y₁ := by rw [Category.assoc, hjf]
          _ = _ := by
            rw [hr]
            simp only [Category.assoc,
              show σ ≫ fst G.X Y₁ = (fst G.X Y₁)⁻¹ from lift_fst _ _,
              GrpObj.comp_inv, hjf, g]
      have hfst : inverseTranslationPair B ≫ fst G.X Z =
          (B.domainInclusion B ≫ fst G.X Z)⁻¹ := lift_fst _ _
      change (u₂ ≫ inverseTranslationPair B) ≫ fst G.X Z = (r ≫ β) ≫ fst G.X Z
      calc
        _ = (t ≫ β ≫ fst G.X Z)⁻¹ := by
          rw [Category.assoc, hfst, GrpObj.comp_inv,
            ← Category.assoc u₂, hu₂, Category.assoc]
        _ = _ := by
          rw [hβf, Category.assoc, hβf, hh]
    · change (u₂ ≫ inverseTranslationPair B) ≫ snd G.X Z = (r ≫ β) ≫ snd G.X Z
      simp only [Category.assoc, inverseTranslationPair, lift_snd, hβs]
      simpa only [Category.assoc, u₃] using hcomp
  refine ⟨z, u₂.left s, d.image_height_one, hu₂s, ?_⟩
  exact (congrArg (fun f : R ⟶ Z₁ ↦ f.left s) hb).trans
    ((congrArg β.left hrs).trans hwβ)

/-- Every defined translation with input on the closure of the height-one
point has value in the same closure. -/
theorem translation_preserves_divisor_closure (z : Z.left) (u : (B.domainOver B).left)
    (hu : let : GeometricallyIntegral (snd G.X Z).left := modelProjection_geometricallyIntegral G Z
      (B.domainInclusion B).left u = fiberGenericPoint (snd G.X Z).left z)
    (hi : (inverseTranslationPair B).left u = (B.domainInclusion B).left u)
    (v : (B.domainOver B).left)
    (hv : (snd G.X Z).left ((B.domainInclusion B).left v) ∈ closure ({z} : Set Z.left)) :
    (B.actionHom B).left v ∈ closure ({z} : Set Z.left) := by
  let π := (snd G.X Z).left
  let i := (B.domainInclusion B).left
  have : GeometricallyIntegral π := modelProjection_geometricallyIntegral G Z
  have : Smooth π := inferInstanceAs (Smooth (pullback.snd G.X.hom Z.hom))
  have huz : π (i u) = z := by
    rw [show i u = fiberGenericPoint π z from hu, fiberGenericPoint_image]
  have hval : (B.actionHom B).left u = z := by
    have he : inverseTranslationPair B ≫ snd G.X Z = B.actionHom B := lift_snd _ _
    exact (congrArg (fun f : B.domainOver B ⟶ Z ↦ f.left u) he).symm.trans
      ((congrArg π hi).trans huz)
  obtain ⟨w, hw, hπw⟩ := (Flat.generalizingMap π) (specializes_iff_mem_closure.mpr hv)
  have h1 : i u ⤳ i v := by
    rw [show i u = fiberGenericPoint π z from hu]
    exact (fiberGenericPoint_specializes π z w hπw).trans hw
  have h2 : u ⤳ v := i.isOpenEmbedding.isInducing.specializes_iff.mp h1
  apply specializes_iff_mem_closure.mp
  rw [← hval]
  exact h2.map (B.actionHom B).left.continuous

end Langlands.GroupScheme
