import Langlands.GroupScheme.Absolute.BorelConjugateCoverProof
import Langlands.GroupScheme.Absolute.BorelPointContainmentDensity
import Langlands.GroupScheme.Absolute.PrescribedBorelQuotient
import Langlands.GroupScheme.SolvableProperFixedPointProof

/-! # Closed images of saturated sets and twisted saturation along a Borel subgroup -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed

open Langlands.GroupScheme Langlands.GroupScheme.BorelPointContainment

variable {k : Type u} [Field k]

local notation "pt" => IsLocalRing.closedPoint k

/-- A rational point lying over a point of the image of a closed set comes from a rational
point of that closed set. -/
theorem exists_rationalPoint_of_mem_image [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (φ : X ⟶ Y) {A : Set X.left}
    (hA : IsClosed A) (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)
    (hy : y.left pt ∈ φ.left '' A) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, x.left pt ∈ A ∧ x ≫ φ = y := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨a, ha, hay⟩ := hy
  have hZ : IsClosed (A ∩ φ.left ⁻¹' {y.left pt}) :=
    hA.inter ((isClosed_rationalPoint y).preimage φ.left.continuous)
  obtain ⟨z, ⟨hzA, hzy⟩, hzc⟩ := nonempty_inter_closedPoints
    (⟨a, ha, hay⟩ : (A ∩ φ.left ⁻¹' {y.left pt}).Nonempty) hZ.isLocallyClosed
  obtain ⟨x, rfl⟩ := exists_rationalPoint_of_isClosed z hzc
  exact ⟨x, hzA, rationalPoint_ext (by rw [comp_left_apply]; exact hzy)⟩

/-- Let `F : X ⟶ Y` be an open surjective morphism of schemes of finite type over an
algebraically closed field, and `A` a closed subset of `X` such that, for rational points, `x ∈ A`
and `F x = F x'` imply `x' ∈ A`. Then `F(A)` is closed. -/
theorem isClosed_image_of_saturated [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [CompactSpace X.left]
    [QuasiSeparatedSpace X.left] [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    (F : X ⟶ Y) (hopen : IsOpenMap F.left) (hsurj : Function.Surjective F.left)
    {A : Set X.left} (hA : IsClosed A)
    (hsat : ∀ x x' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, x ≫ F = x' ≫ F →
      x.left pt ∈ A → x'.left pt ∈ A) :
    IsClosed (F.left '' A) := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : LocallyOfFiniteType F.left := by
    have : LocallyOfFiniteType (F.left ≫ Y.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ Y.hom
  have hAc : IsConstructible A := by
    rw [← isConstructible_compl]
    have : IsNoetherian X.left := ⟨⟩
    exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hA.isOpen_compl
  have hFA : IsConstructible (F.left '' A) := F.left.isConstructible_image hAc
  have hpre : F.left ⁻¹' (F.left '' A) ⊆ A := by
    intro x' hx'
    by_contra hx'A
    have hD : IsConstructible (F.left ⁻¹' (F.left '' A) \ A) :=
      (F.left.isConstructible_preimage hFA).sdiff hAc
    have hne : (F.left ⁻¹' (F.left '' A) \ A) ∩ closedPoints X.left ≠ ∅ := by
      intro h
      have := BorelConjugateCover.eq_empty_of_isConstructible_of_inter_closedPoints hD h
      exact (Set.eq_empty_iff_forall_notMem.1 this) x' ⟨hx', hx'A⟩
    obtain ⟨w, ⟨hwA, hwA'⟩, hwc⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨x, rfl⟩ := exists_rationalPoint_of_isClosed w hwc
    obtain ⟨z, hzA, hzx⟩ := exists_rationalPoint_of_mem_image F hA (x ≫ F) hwA
    exact hwA' (hsat z x hzx hzA)
  have hcompl : (F.left '' A)ᶜ = F.left '' Aᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ hxA
      exact hx (hpre hxA)
  rw [← isOpen_compl_iff, hcompl]
  exact hopen _ hA.isOpen_compl

local notation "Pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

section Saturation

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The twisted translation `(g, x) ↦ g⁻¹ x τ(g)` of `G × G` to `G`. -/
def twistedTranslate (τ : G.X ⟶ G.X) : G.X ⊗ G.X ⟶ G.X :=
  (fst G.X G.X)⁻¹ * snd G.X G.X * (fst G.X G.X ≫ τ)

theorem comp_twistedTranslate (τ : G.X ⟶ G.X) {T : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ G.X ⊗ G.X) :
    z ≫ twistedTranslate τ =
      (z ≫ fst G.X G.X)⁻¹ * (z ≫ snd G.X G.X) * (z ≫ fst G.X G.X ≫ τ) := by
  simp only [twistedTranslate, MonObj.comp_mul, GrpObj.comp_inv]

/-- Let `i : B ⟶ G` be a Borel subgroup of a smooth connected affine group `G` over an
algebraically closed field, `τ` an endomorphism of `G`, and `Y ⊆ G` a closed subset whose rational
points are stable under the twisted action `y ↦ b⁻¹ y τ(b)` of `B(k)`. Then the rational points
`x` with `g⁻¹ x τ(g) ∈ Y` for some `g ∈ G(k)` are the rational points of a closed subset of `G`. -/
theorem exists_isClosed_twisted_saturation [IsAlgClosed k]
    [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    {B : GroupScheme (Spec (CommRingCat.of k))} {i : B ⟶ G} (hi : IsBorelSubgroup i)
    (τ : G ⟶ G) {Y : Set G.X.left} (hY : IsClosed Y)
    (hstable : ∀ (b : Pt ⟶ B.X) (y : Pt ⟶ G.X), y.left pt ∈ Y →
      ((b ≫ i.hom.hom)⁻¹ * y * (b ≫ i.hom.hom ≫ τ.hom.hom)).left pt ∈ Y) :
    ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ x : Pt ⟶ G.X,
      x.left pt ∈ Z ↔ ∃ g : Pt ⟶ G.X, (g⁻¹ * x * (g ≫ τ.hom.hom)).left pt ∈ Y := by
  obtain ⟨Q, q, hQ, hqs, hqsurj, hqq, hq⟩ :=
    hi.exists_properQuotient_of_solvableProperFixedPoint solvableProperFixedPoint
  have : IsProper Q.hom := hQ
  have : Smooth q.left := hqs
  have : Surjective q.left := hqsurj
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
  have : QuasiSeparatedSpace Q.left := quasiSeparatedSpace_of_quasiSeparated Q.hom
  have : LocallyOfFiniteType (G.X ⊗ G.X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst G.X.hom G.X.hom ≫ G.X.hom)
    infer_instance
  have : LocallyOfFiniteType (Q ⊗ G.X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst Q.hom G.X.hom ≫ Q.hom)
    infer_instance
  have : QuasiCompact (Q ⊗ G.X).hom := by
    change QuasiCompact (Limits.pullback.fst Q.hom G.X.hom ≫ Q.hom)
    infer_instance
  have : QuasiSeparated (Q ⊗ G.X).hom := by
    change QuasiSeparated (Limits.pullback.fst Q.hom G.X.hom ≫ Q.hom)
    infer_instance
  have : IsAffine (G.X ⊗ G.X).left := by
    change IsAffine (Limits.pullback G.X.hom G.X.hom)
    infer_instance
  have : CompactSpace (Q ⊗ G.X).left :=
    QuasiCompact.compactSpace_of_compactSpace (Q ⊗ G.X).hom
  have : QuasiSeparatedSpace (Q ⊗ G.X).left :=
    quasiSeparatedSpace_of_quasiSeparated (Q ⊗ G.X).hom
  let Ψ := twistedTranslate τ.hom.hom
  let E : Set (G.X ⊗ G.X).left := Ψ.left ⁻¹' Y
  have hE : IsClosed E := hY.preimage Ψ.left.continuous
  let F : G.X ⊗ G.X ⟶ Q ⊗ G.X := q ⊗ₘ 𝟙 G.X
  have hFs : Smooth F.left :=
    MorphismProperty.pullbackMap (P := @Smooth) hqs (show Smooth (𝟙 G.X.left) by infer_instance)
      (Over.w q).symm (Over.w (𝟙 G.X)).symm
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hFsurj : Surjective F.left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u}) hqsurj
      (show Surjective (𝟙 G.X.left) by infer_instance) (Over.w q).symm (Over.w (𝟙 G.X)).symm
  have hFopen : IsOpenMap F.left := by
    have : UniversallyOpen F.left := UniversallyOpen.of_flat _
    exact F.left.isOpenMap
  have hFsnd : F ≫ snd Q G.X = snd G.X G.X := by
    simp [F]
  have hsat : ∀ z z' : Pt ⟶ G.X ⊗ G.X, z ≫ F = z' ≫ F → z.left pt ∈ E → z'.left pt ∈ E := by
    intro z z' hzz' hz
    have h1 : (z ≫ fst G.X G.X) ≫ q = (z' ≫ fst G.X G.X) ≫ q := by
      have := congrArg (· ≫ fst Q G.X) hzz'
      simpa [F] using this
    have h2 : z ≫ snd G.X G.X = z' ≫ snd G.X G.X := by
      have := congrArg (· ≫ snd Q G.X) hzz'
      simpa [hFsnd] using this
    obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.1 ((hq Pt _ _).1 h1)
    have hg' : z' ≫ fst G.X G.X = (z ≫ fst G.X G.X) * (b ≫ i.hom.hom) := by
      rw [hb, mul_inv_cancel_left]
    have hz' : z' ≫ Ψ = (b ≫ i.hom.hom)⁻¹ * (z ≫ Ψ) * (b ≫ i.hom.hom ≫ τ.hom.hom) := by
      simp only [Ψ, comp_twistedTranslate]
      rw [← Category.assoc z' (fst G.X G.X) τ.hom.hom, hg', ← h2, MonObj.mul_comp]
      simp only [Category.assoc, mul_inv_rev, mul_assoc]
    have := hstable b (z ≫ Ψ) hz
    rw [← hz'] at this
    exact this
  have hFE : IsClosed (F.left '' E) :=
    isClosed_image_of_saturated F hFopen (Scheme.Hom.surjective F.left) hE hsat
  refine ⟨(snd G.X G.X).left '' E, ?_, ?_⟩
  · have himg : (snd G.X G.X).left '' E = (snd Q G.X).left '' (F.left '' E) := by
      rw [Set.image_image, ← hFsnd]
      rfl
    rw [himg]
    exact (Limits.pullback.snd Q.hom G.X.hom).isClosedMap _ hFE
  · intro x
    constructor
    · intro hx
      obtain ⟨z, hzE, hzx⟩ := exists_rationalPoint_of_mem_image (snd G.X G.X) hE x hx
      refine ⟨z ≫ fst G.X G.X, ?_⟩
      have h : z ≫ Ψ = (z ≫ fst G.X G.X)⁻¹ * x * (z ≫ fst G.X G.X ≫ τ.hom.hom) := by
        rw [comp_twistedTranslate, hzx]
      rw [Category.assoc, ← h]
      exact hzE
    · rintro ⟨g, hg⟩
      refine ⟨(lift g x).left pt, ?_, ?_⟩
      · change (lift g x ≫ Ψ).left pt ∈ Y
        rw [comp_twistedTranslate, lift_fst, lift_snd, lift_fst_assoc]
        exact hg
      · rw [← comp_left_apply, lift_snd]

end Saturation

end Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed
