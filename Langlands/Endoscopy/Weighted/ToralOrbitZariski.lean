import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassSaturation
import Langlands.GroupScheme.UnipotentAffineOrbitClosedProof
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectProof
import Langlands.GroupScheme.Absolute.BorelMaximalTorusReduction
import Langlands.GroupScheme.SchemeAction

/-! # Zariski closedness of orbits through a point fixed by a maximal torus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.TorusFixedOrbit

open Langlands.GroupScheme Langlands.GroupScheme.BorelPointContainment
  Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed

variable {k : Type u} [Field k]

local notation "pt" => IsLocalRing.closedPoint k

local notation "Pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

section Saturation

variable {G : GroupScheme (Spec (CommRingCat.of k))} {X : Over (Spec (CommRingCat.of k))}

/-- The morphism `(g, x) ↦ g⁻¹ • x` of `G × X` to `X` for an action `a` of `G` on `X`. -/
def inverseTranslate (a : SchemeAction G X) : G.X ⊗ X ⟶ X :=
  a.act (fst G.X X)⁻¹ (snd G.X X)

theorem comp_inverseTranslate (a : SchemeAction G X) {T : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ G.X ⊗ X) :
    z ≫ inverseTranslate a = a.act (z ≫ fst G.X X)⁻¹ (z ≫ snd G.X X) := by
  rw [inverseTranslate, SchemeAction.naturality, GrpObj.comp_inv]

/-- Let `i : B ⟶ G` be a Borel subgroup of a smooth connected affine group `G` over an
algebraically closed field, acting on an affine scheme `X` of finite type, and let `Y ⊆ X` be a
closed subset whose rational points are stable under `B(k)`. Then the rational points `x` with
`g⁻¹ • x ∈ Y` for some `g ∈ G(k)` are the rational points of a closed subset of `X`. -/
theorem exists_isClosed_saturation [IsAlgClosed k]
    [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    [IsAffine X.left] [LocallyOfFiniteType X.hom]
    {B : GroupScheme (Spec (CommRingCat.of k))} {i : B ⟶ G} (hi : IsBorelSubgroup i)
    (a : SchemeAction G X) {Y : Set X.left} (hY : IsClosed Y)
    (hstable : ∀ (b : Pt ⟶ B.X) (y : Pt ⟶ X), y.left pt ∈ Y →
      (a.act (b ≫ i.hom.hom) y).left pt ∈ Y) :
    ∃ Z : Set X.left, IsClosed Z ∧ ∀ x : Pt ⟶ X,
      x.left pt ∈ Z ↔ ∃ g : Pt ⟶ G.X, (a.act g⁻¹ x).left pt ∈ Y := by
  obtain ⟨Q, q, hQ, hqs, hqsurj, hqq, hq⟩ :=
    hi.exists_properQuotient_of_solvableProperFixedPoint solvableProperFixedPoint
  have : IsProper Q.hom := hQ
  have : Smooth q.left := hqs
  have : Surjective q.left := hqsurj
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : CompactSpace Q.left := QuasiCompact.compactSpace_of_compactSpace Q.hom
  have : QuasiSeparatedSpace Q.left := quasiSeparatedSpace_of_quasiSeparated Q.hom
  have : LocallyOfFiniteType (G.X ⊗ X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst G.X.hom X.hom ≫ G.X.hom)
    infer_instance
  have : LocallyOfFiniteType (Q ⊗ X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst Q.hom X.hom ≫ Q.hom)
    infer_instance
  have : QuasiCompact (Q ⊗ X).hom := by
    change QuasiCompact (Limits.pullback.fst Q.hom X.hom ≫ Q.hom)
    infer_instance
  have : QuasiSeparated (Q ⊗ X).hom := by
    change QuasiSeparated (Limits.pullback.fst Q.hom X.hom ≫ Q.hom)
    infer_instance
  have : IsAffine (G.X ⊗ X).left := by
    change IsAffine (Limits.pullback G.X.hom X.hom)
    infer_instance
  have : CompactSpace (Q ⊗ X).left :=
    QuasiCompact.compactSpace_of_compactSpace (Q ⊗ X).hom
  have : QuasiSeparatedSpace (Q ⊗ X).left :=
    quasiSeparatedSpace_of_quasiSeparated (Q ⊗ X).hom
  let Ψ := inverseTranslate a
  let E : Set (G.X ⊗ X).left := Ψ.left ⁻¹' Y
  have hE : IsClosed E := hY.preimage Ψ.left.continuous
  let F : G.X ⊗ X ⟶ Q ⊗ X := q ⊗ₘ 𝟙 X
  have hFs : Smooth F.left :=
    MorphismProperty.pullbackMap (P := @Smooth) hqs (show Smooth (𝟙 X.left) by infer_instance)
      (Over.w q).symm (Over.w (𝟙 X)).symm
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hFsurj : Surjective F.left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u}) hqsurj
      (show Surjective (𝟙 X.left) by infer_instance) (Over.w q).symm (Over.w (𝟙 X)).symm
  have hFopen : IsOpenMap F.left := by
    have : UniversallyOpen F.left := UniversallyOpen.of_flat _
    exact F.left.isOpenMap
  have hFsnd : F ≫ snd Q X = snd G.X X := by
    simp [F]
  have hsat : ∀ z z' : Pt ⟶ G.X ⊗ X, z ≫ F = z' ≫ F → z.left pt ∈ E → z'.left pt ∈ E := by
    intro z z' hzz' hz
    have h1 : (z ≫ fst G.X X) ≫ q = (z' ≫ fst G.X X) ≫ q := by
      have := congrArg (· ≫ fst Q X) hzz'
      simpa [F] using this
    have h2 : z ≫ snd G.X X = z' ≫ snd G.X X := by
      have := congrArg (· ≫ snd Q X) hzz'
      simpa [hFsnd] using this
    obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.1 ((hq Pt _ _).1 h1)
    have hg' : z' ≫ fst G.X X = (z ≫ fst G.X X) * (b ≫ i.hom.hom) := by
      rw [hb, mul_inv_cancel_left]
    have hz' : z' ≫ Ψ = a.act (b⁻¹ ≫ i.hom.hom) (z ≫ Ψ) := by
      simp only [Ψ, comp_inverseTranslate]
      rw [← a.act_mul, ← h2, hg', GrpObj.inv_comp, mul_inv_rev]
    have := hstable b⁻¹ (z ≫ Ψ) hz
    rw [← hz'] at this
    exact this
  have hFE : IsClosed (F.left '' E) :=
    isClosed_image_of_saturated F hFopen (Scheme.Hom.surjective F.left) hE hsat
  refine ⟨(snd G.X X).left '' E, ?_, ?_⟩
  · have himg : (snd G.X X).left '' E = (snd Q X).left '' (F.left '' E) := by
      rw [Set.image_image, ← hFsnd]
      rfl
    rw [himg]
    exact (Limits.pullback.snd Q.hom X.hom).isClosedMap _ hFE
  · intro x
    constructor
    · intro hx
      obtain ⟨z, hzE, hzx⟩ := exists_rationalPoint_of_mem_image (snd G.X X) hE x hx
      refine ⟨z ≫ fst G.X X, ?_⟩
      have h : z ≫ Ψ = a.act (z ≫ fst G.X X)⁻¹ x := by
        rw [comp_inverseTranslate, hzx]
      rw [← h]
      exact hzE
    · rintro ⟨g, hg⟩
      refine ⟨(lift g x).left pt, ?_, ?_⟩
      · change (lift g x ≫ Ψ).left pt ∈ Y
        rw [comp_inverseTranslate, lift_fst, lift_snd]
        exact hg
      · rw [← comp_left_apply, lift_snd]

end Saturation

/-- Let `G` be a smooth connected affine group over an algebraically closed field acting on an
affine scheme `X` of finite type, and let `v` be a rational point of `X` fixed by the rational
points of a maximal torus of `G`. Then the orbit `G(k) • v` is the set of rational points of a
closed subset of `X`. -/
theorem exists_isClosed_orbit_of_torus [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    {X : Over (Spec (CommRingCat.of k))} [IsAffine X.left] [LocallyOfFiniteType X.hom]
    (a : SchemeAction G X) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j) (v : Pt ⟶ X)
    (hv : ∀ t : Pt ⟶ T.X, a.act (t ≫ j.hom.hom) v = v) :
    ∃ Z : Set X.left, IsClosed Z ∧ ∀ y : Pt ⟶ X,
      y.left pt ∈ Z ↔ ∃ g : Pt ⟶ G.X, y = a.act g v := by
  obtain ⟨B, i, hi, -, f, hfj⟩ := maximalToriLieInBorels G T j hj
  have : Smooth B.X.hom := hi.smooth
  have : ConnectedSpace B.X.left := hi.connectedSpace
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have : IsAffineHom B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have : LocallyOfFiniteType B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have hf : IsMaximalTorus f :=
    IsMaximalTorus.of_comp hi.isClosedSubgroup (by rw [hfj]; exact hj)
  obtain ⟨U, u, hu, hUs, hUc, hUu, hUn, -, hmult⟩ :=
    solvableMaximalTorusSemidirect k B hi.isSolvableGroupScheme T f hf
  have : Smooth U.X.hom := hUs
  have : IsClosedImmersion u.hom.hom.left := hu
  have : IsAffineHom U.X.hom := (Over.w u.hom.hom) ▸ inferInstance
  have hfj2 : f.hom.hom ≫ i.hom.hom = j.hom.hom := by rw [← Grp.comp_hom_hom, hfj]
  have hUconj : ∀ (g : Pt ⟶ B.X) (n : Pt ⟶ U.X), ∃ n' : Pt ⟶ U.X,
      n' ≫ u.hom.hom = g * (n ≫ u.hom.hom) * g⁻¹ := fun g n =>
    SubgroupFunctor.mem_range.1
      (hUn Pt g _ (Subgroup.mem_top _) (SubgroupFunctor.mem_range.2 ⟨n, rfl⟩))
  -- The orbit of `v` under the unipotent radical of `B` is closed.
  let aU := a.restrict (u ≫ i)
  let ν := aU.act (𝟙 U.X) (toUnit U.X ≫ v)
  have hV : IsClosed (Set.range ν.left) := unipotentAffineOrbitClosed k U hUu X aU v
  have hν : ∀ n : Pt ⟶ U.X, n ≫ ν = a.act (n ≫ u.hom.hom ≫ i.hom.hom) v := by
    intro n
    simp only [ν, aU, SchemeAction.naturality, SchemeAction.restrict_act, Grp.comp_hom_hom]
    congr 1
    rw [← Category.assoc, toUnit_unique (n ≫ toUnit U.X) (𝟙 _), Category.id_comp]
  have hmemV : ∀ y : Pt ⟶ X, y.left pt ∈ Set.range ν.left ↔
      ∃ n : Pt ⟶ U.X, y = a.act (n ≫ u.hom.hom ≫ i.hom.hom) v := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨n, -, hn⟩ := exists_rationalPoint_of_mem_image ν isClosed_univ y ⟨x, trivial, hx⟩
      exact ⟨n, by rw [← hn, hν]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n.left pt, by rw [← hν, comp_left_apply]⟩
  -- Every rational point of `B` is a product `f(t) u(n)`.
  have hdecomp : ∀ b : Pt ⟶ B.X, ∃ (n : Pt ⟶ U.X) (t : Pt ⟶ T.X),
      b = (t ≫ f.hom.hom) * (n ≫ u.hom.hom) := by
    intro b
    let mult := subgroupMultiplication u f
    have : IsIso mult := hmult
    obtain ⟨w, hw⟩ : ∃ w, w ≫ mult = b⁻¹ := ⟨b⁻¹ ≫ inv mult, by simp⟩
    obtain ⟨m₀, t₀, rfl⟩ : ∃ m t, w = lift m t := ⟨_, _, (lift_comp_fst_snd w).symm⟩
    rw [comp_subgroupMultiplication] at hw
    refine ⟨m₀⁻¹, t₀⁻¹, ?_⟩
    rw [GrpObj.inv_comp, GrpObj.inv_comp, ← mul_inv_rev, hw, inv_inv]
  -- The orbit of `v` under `U` is stable under `B(k)`.
  have hstable : ∀ (b : Pt ⟶ B.X) (y : Pt ⟶ X), y.left pt ∈ Set.range ν.left →
      (a.act (b ≫ i.hom.hom) y).left pt ∈ Set.range ν.left := by
    intro b y hy
    obtain ⟨n, rfl⟩ := (hmemV y).1 hy
    obtain ⟨n₀, t, rfl⟩ := hdecomp b
    obtain ⟨m, hm⟩ := hUconj (t ≫ f.hom.hom) (n₀ * n)
    refine (hmemV _).2 ⟨m, ?_⟩
    have key : ((t ≫ f.hom.hom) * (n₀ ≫ u.hom.hom)) * (n ≫ u.hom.hom) =
        (m ≫ u.hom.hom) * (t ≫ f.hom.hom) := by
      rw [hm, MonObj.mul_comp]
      group
    rw [← a.act_mul, ← Category.assoc n, ← MonObj.mul_comp, key, MonObj.mul_comp, a.act_mul,
      Category.assoc, Category.assoc t, hfj2, hv]
  obtain ⟨Z, hZ, hmemZ⟩ := exists_isClosed_saturation hi a hV hstable
  refine ⟨Z, hZ, fun y => (hmemZ y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨n, hn⟩ := (hmemV _).1 hg
    refine ⟨g * (n ≫ u.hom.hom ≫ i.hom.hom), ?_⟩
    rw [a.act_mul, ← hn, ← a.act_mul, mul_inv_cancel, a.act_one]
  · rintro ⟨g, rfl⟩
    refine ⟨g, (hmemV _).2 ⟨1, ?_⟩⟩
    rw [← a.act_mul, inv_mul_cancel, a.act_one, MonObj.one_comp, a.act_one]

end Langlands.Endoscopy.Weighted.TorusFixedOrbit
