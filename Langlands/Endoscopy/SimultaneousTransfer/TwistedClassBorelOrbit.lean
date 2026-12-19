import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassSaturation
import Langlands.GroupScheme.UnipotentAffineOrbitClosedProof
import Langlands.GroupScheme.AffineHomImageProof
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectProof
import Langlands.GroupScheme.SchemeActionOfPointLaws

/-! # Closedness of twisted orbits of the identity in a connected solvable group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed

open Langlands.GroupScheme Langlands.GroupScheme.BorelPointContainment

variable {k : Type u} [Field k]

local notation "pt" => IsLocalRing.closedPoint k

local notation "Pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

section Action

variable {U B : GroupScheme (Spec (CommRingCat.of k))}

/-- The twisted conjugation `(n, x) ↦ u(n) x e(u(n))⁻¹` of a subgroup `u : U ⟶ B` on `B`,
twisted by an endomorphism `e` of `B`. -/
def twistedSubgroupAction (u : U ⟶ B) (e : B ⟶ B) : U.X ⊗ B.X ⟶ B.X :=
  (fst U.X B.X ≫ u.hom.hom) * snd U.X B.X * (fst U.X B.X ≫ u.hom.hom ≫ e.hom.hom)⁻¹

theorem lift_twistedSubgroupAction (u : U ⟶ B) (e : B ⟶ B)
    {Z : Over (Spec (CommRingCat.of k))} (n : Z ⟶ U.X) (x : Z ⟶ B.X) :
    lift n x ≫ twistedSubgroupAction u e =
      (n ≫ u.hom.hom) * x * (n ≫ u.hom.hom ≫ e.hom.hom)⁻¹ := by
  simp only [twistedSubgroupAction, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd]

/-- The twisted conjugation as a scheme action of `U` on `B`. -/
@[instance_reducible]
def twistedSubgroupSchemeAction (u : U ⟶ B) (e : B ⟶ B) : SchemeAction U B.X :=
  schemeActionOfPointLaws (twistedSubgroupAction u e)
    (fun x => by
      rw [lift_twistedSubgroupAction, MonObj.one_comp, ← Category.assoc, MonObj.one_comp,
        MonObj.one_comp]
      group)
    (fun h h' x => by
      rw [lift_twistedSubgroupAction, lift_twistedSubgroupAction, lift_twistedSubgroupAction,
        MonObj.mul_comp, ← Category.assoc (h * h'), MonObj.mul_comp, MonObj.mul_comp,
        Category.assoc, Category.assoc]
      group)

theorem comp_twistedSubgroupSchemeAction_orbit (u : U ⟶ B) (e : B ⟶ B)
    {Z : Over (Spec (CommRingCat.of k))} (n : Z ⟶ U.X) :
    n ≫ (twistedSubgroupSchemeAction u e).act (𝟙 U.X) (toUnit U.X ≫ 1) =
      (n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom)⁻¹ := by
  change n ≫ lift (𝟙 U.X) (toUnit U.X ≫ 1) ≫ twistedSubgroupAction u e = _
  rw [← Category.assoc, comp_lift, Category.comp_id, lift_twistedSubgroupAction,
    MonObj.comp_one, MonObj.comp_one, mul_one]

end Action

/-- Let `B` be a smooth connected solvable affine group over an algebraically closed field,
`f : T ⟶ B` a maximal torus, `e` an automorphism of `B` and `d` an endomorphism of `T` with
`f ∘ d = e ∘ f`. Then the rational points `b e(b)⁻¹`, `b ∈ B(k)`, are the rational points of a
closed subset of `B`. -/
theorem exists_isClosed_twistedOrbit_of_solvable [IsAlgClosed k]
    {B : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth B.X.hom] [IsAffineHom B.X.hom] [ConnectedSpace B.X.left]
    (hB : IsSolvableGroupScheme B) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {f : T.toGrp ⟶ B} (hf : IsMaximalTorus f) (e : B ≅ B) (d : T.toGrp ⟶ T.toGrp)
    (hfe : f ≫ e.hom = d ≫ f) :
    ∃ Y : Set B.X.left, IsClosed Y ∧ ∀ y : Pt ⟶ B.X,
      y.left pt ∈ Y ↔ ∃ b : Pt ⟶ B.X, y = b * (b ≫ e.hom.hom.hom)⁻¹ := by
  obtain ⟨U, u, hu, hUs, hUc, hUu, hUn, hUmax, hmult⟩ :=
    solvableMaximalTorusSemidirect k B hB T f hf
  have : Smooth U.X.hom := hUs
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsClosedImmersion u.hom.hom.left := hu
  have : IsAffineHom U.X.hom := (Over.w u.hom.hom) ▸ inferInstance
  have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have : IsClosedImmersion f.hom.hom.left := hf.2.1
  have : IsAffineHom T.X.hom := (Over.w f.hom.hom) ▸ inferInstance
  have : LocallyOfFiniteType T.X.hom := (Over.w f.hom.hom) ▸ inferInstance
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  have hfe2 : f.hom.hom ≫ e.hom.hom.hom = d.hom.hom ≫ f.hom.hom := by
    rw [← Grp.comp_hom_hom, hfe, Grp.comp_hom_hom]
  -- `e` preserves the unipotent radical, which is normal.
  have hUe : ∀ n : Pt ⟶ U.X, ∃ n' : Pt ⟶ U.X,
      n' ≫ u.hom.hom = n ≫ u.hom.hom ≫ e.hom.hom.hom := by
    intro n
    obtain ⟨n', hn'⟩ := SubgroupFunctor.mem_range.1
      (hUmax U (u ≫ e.hom) (hu.comp (IsClosedSubgroup.of_iso e)) hUu Pt
        (SubgroupFunctor.mem_range.2 ⟨n, rfl⟩))
    exact ⟨n', by rw [hn', Grp.comp_hom_hom]⟩
  have hUconj : ∀ (g : Pt ⟶ B.X) (n : Pt ⟶ U.X), ∃ n' : Pt ⟶ U.X,
      n' ≫ u.hom.hom = g * (n ≫ u.hom.hom) * g⁻¹ := fun g n =>
    SubgroupFunctor.mem_range.1
      (hUn Pt g _ (Subgroup.mem_top _) (SubgroupFunctor.mem_range.2 ⟨n, rfl⟩))
  -- The twisted orbit of the identity under the unipotent radical is closed.
  let a := twistedSubgroupSchemeAction u e.hom
  let ν := a.act (𝟙 U.X) (toUnit U.X ≫ 1)
  have hV : IsClosed (Set.range ν.left) := unipotentAffineOrbitClosed k U hUu B.X a 1
  have hν : ∀ n : Pt ⟶ U.X,
      n ≫ ν = (n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom.hom)⁻¹ :=
    fun n => comp_twistedSubgroupSchemeAction_orbit u e.hom n
  have hmemV : ∀ y : Pt ⟶ B.X, y.left pt ∈ Set.range ν.left ↔
      ∃ n : Pt ⟶ U.X, y = (n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom.hom)⁻¹ := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨n, -, hn⟩ := exists_rationalPoint_of_mem_image ν isClosed_univ y ⟨x, trivial, hx⟩
      exact ⟨n, by rw [← hn, hν]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n.left pt, by rw [← hν, comp_left_apply]⟩
  -- The torus homomorphism `t ↦ t d(t)⁻¹` and its fppf image.
  let ψ : T.toGrp ⟶ T.toGrp := 𝟙 T.toGrp / d
  have hψ : ∀ t : Pt ⟶ T.X, t ≫ ψ.hom.hom = t * (t ≫ d.hom.hom)⁻¹ := by
    intro t
    change t ≫ (𝟙 T.toGrp / d).hom.hom = _
    rw [Grp.Hom.hom_hom_div, GrpObj.comp_div, div_eq_mul_inv]
    rfl
  have hψf : ∀ t : Pt ⟶ T.X, t ≫ ψ.hom.hom ≫ f.hom.hom =
      (t ≫ f.hom.hom) * (t ≫ f.hom.hom ≫ e.hom.hom.hom)⁻¹ := by
    intro t
    rw [← Category.assoc, hψ, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ← hfe2]
  obtain ⟨I, qψ, iψ, hIl, hIa, hiψ, hqi, hfppf⟩ := affineHomImage k T.toGrp T.toGrp ψ
  have : LocallyOfFiniteType I.X.hom := hIl
  have : IsAffineHom I.X.hom := hIa
  have : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  have : IsClosedImmersion iψ.hom.hom.left := hiψ
  have hqflat : Flat qψ.hom.hom.left := hfppf.1
  have hqsurj : Surjective qψ.hom.hom.left := hfppf.2.1
  have hqlfp : LocallyOfFinitePresentation qψ.hom.hom.left := hfppf.2.2.1
  have hqi' : qψ.hom.hom ≫ iψ.hom.hom = ψ.hom.hom := by rw [← Grp.comp_hom_hom, hqi]
  -- Products.
  have : LocallyOfFiniteType (U.X ⊗ T.X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst U.X.hom T.X.hom ≫ U.X.hom)
    infer_instance
  have : LocallyOfFiniteType (U.X ⊗ I.X).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst U.X.hom I.X.hom ≫ U.X.hom)
    infer_instance
  have : IsAffine (U.X ⊗ T.X).left := by
    change IsAffine (Limits.pullback U.X.hom T.X.hom)
    infer_instance
  have : IsAffine (U.X ⊗ I.X).left := by
    change IsAffine (Limits.pullback U.X.hom I.X.hom)
    infer_instance
  let Φ : U.X ⊗ T.X ⟶ U.X ⊗ I.X := 𝟙 U.X ⊗ₘ qψ.hom.hom
  let J : U.X ⊗ I.X ⟶ U.X ⊗ T.X := 𝟙 U.X ⊗ₘ iψ.hom.hom
  let mult := subgroupMultiplication u f
  have : IsIso mult := hmult
  have : IsIso mult.left := (inferInstance : IsIso ((Over.forget _).map mult))
  have : Flat Φ.left :=
    MorphismProperty.pullbackMap (P := @Flat) (show Flat (𝟙 U.X.left) by infer_instance)
      hqflat (Over.w (𝟙 U.X)).symm (Over.w qψ.hom.hom).symm
  have : LocallyOfFinitePresentation Φ.left :=
    MorphismProperty.pullbackMap (P := @LocallyOfFinitePresentation)
      (show LocallyOfFinitePresentation (𝟙 U.X.left) by infer_instance)
      hqlfp (Over.w (𝟙 U.X)).symm (Over.w qψ.hom.hom).symm
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : Surjective Φ.left :=
    MorphismProperty.pullbackMap (P := @Surjective.{u})
      (show Surjective (𝟙 U.X.left) by infer_instance)
      hqsurj (Over.w (𝟙 U.X)).symm (Over.w qψ.hom.hom).symm
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsClosedImmersion J.left :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (show IsClosedImmersion (𝟙 U.X.left) by infer_instance)
      ‹IsClosedImmersion iψ.hom.hom.left› (Over.w (𝟙 U.X)).symm (Over.w iψ.hom.hom).symm
  have hΦopen : IsOpenMap Φ.left := by
    have : UniversallyOpen Φ.left := UniversallyOpen.of_flat _
    exact Φ.left.isOpenMap
  have hzy : ∀ (m : Pt ⟶ U.X) (t : Pt ⟶ T.X), ((lift m t ≫ Φ) ≫ J) ≫ mult =
      (m ≫ u.hom.hom) * (t ≫ ψ.hom.hom ≫ f.hom.hom) := by
    intro m t
    have h : (lift m t ≫ Φ) ≫ J = lift m (t ≫ ψ.hom.hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Φ, J]
      · simp only [Φ, J, Category.assoc, tensorHom_snd, tensorHom_snd_assoc, lift_snd,
          lift_snd_assoc]
        rw [hqi']
    rw [h, comp_subgroupMultiplication, Category.assoc]
  -- The closed set `A` of pairs `(m, t)` with `f(t)⁻¹ u(m) f(t)` in the orbit.
  let α : U.X ⊗ T.X ⟶ B.X := (snd U.X T.X ≫ f.hom.hom)⁻¹ * (fst U.X T.X ≫ u.hom.hom) *
    (snd U.X T.X ≫ f.hom.hom)
  have hα : ∀ (m : Pt ⟶ U.X) (t : Pt ⟶ T.X), lift m t ≫ α =
      (t ≫ f.hom.hom)⁻¹ * (m ≫ u.hom.hom) * (t ≫ f.hom.hom) := by
    intro m t
    simp only [α, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc]
  let A : Set (U.X ⊗ T.X).left := α.left ⁻¹' Set.range ν.left
  have hA : IsClosed A := hV.preimage α.left.continuous
  have hmemA : ∀ z : Pt ⟶ U.X ⊗ T.X, z.left pt ∈ A ↔ (z ≫ α).left pt ∈ Set.range ν.left :=
    fun z => Iff.rfl
  -- Saturation of `A` along `Φ`.
  have hsat : ∀ z z' : Pt ⟶ U.X ⊗ T.X, z ≫ Φ = z' ≫ Φ → z.left pt ∈ A → z'.left pt ∈ A := by
    intro z z' hzz' hz
    obtain ⟨m, t, rfl⟩ : ∃ m t, z = lift m t := ⟨_, _, (lift_comp_fst_snd z).symm⟩
    obtain ⟨m', t', rfl⟩ : ∃ m t, z' = lift m t := ⟨_, _, (lift_comp_fst_snd z').symm⟩
    have h1 : m = m' := by
      have := congrArg (· ≫ fst U.X I.X) hzz'
      simpa [Φ] using this
    subst h1
    have h2 : t ≫ ψ.hom.hom = t' ≫ ψ.hom.hom := by
      have := congrArg (· ≫ snd U.X I.X ≫ iψ.hom.hom) hzz'
      simp only [Φ, Category.assoc, tensorHom_snd_assoc, lift_snd_assoc] at this
      simpa only [hqi'] using this
    have h2' : t * (t ≫ d.hom.hom)⁻¹ = t' * (t' ≫ d.hom.hom)⁻¹ := by
      rw [← hψ, ← hψ]
      exact h2
    obtain ⟨s, hs⟩ : ∃ s, s = t⁻¹ * t' := ⟨_, rfl⟩
    have hsd : s ≫ d.hom.hom = s := by
      have h3 : (t ≫ d.hom.hom)⁻¹ = t⁻¹ * (t' * (t' ≫ d.hom.hom)⁻¹) := by
        rw [← h2']
        group
      rw [hs, MonObj.mul_comp, GrpObj.inv_comp, h3]
      group
    have hsfe : s ≫ f.hom.hom ≫ e.hom.hom.hom = s ≫ f.hom.hom := by
      rw [hfe2, ← Category.assoc, hsd]
    have ht'f : t' ≫ f.hom.hom = (t ≫ f.hom.hom) * (s ≫ f.hom.hom) := by
      rw [← MonObj.mul_comp, hs, mul_inv_cancel_left]
    obtain ⟨n, hn⟩ := (hmemV _).1 ((hmemA _).1 hz)
    obtain ⟨n₂, hn₂⟩ := hUconj (s ≫ f.hom.hom)⁻¹ n
    refine (hmemA _).2 ((hmemV _).2 ⟨n₂, ?_⟩)
    have hn₂e : n₂ ≫ u.hom.hom ≫ e.hom.hom.hom =
        (s ≫ f.hom.hom)⁻¹ * (n ≫ u.hom.hom ≫ e.hom.hom.hom) * (s ≫ f.hom.hom) := by
      rw [← Category.assoc, hn₂]
      simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hsfe, inv_inv]
    have hn' : (t ≫ f.hom.hom)⁻¹ * (m ≫ u.hom.hom) * (t ≫ f.hom.hom) =
        (n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom.hom)⁻¹ := by
      rw [← hn, hα]
    rw [hα, hn₂e, hn₂, ht'f]
    calc ((t ≫ f.hom.hom) * (s ≫ f.hom.hom))⁻¹ * (m ≫ u.hom.hom) *
          ((t ≫ f.hom.hom) * (s ≫ f.hom.hom))
        = (s ≫ f.hom.hom)⁻¹ * ((t ≫ f.hom.hom)⁻¹ * (m ≫ u.hom.hom) *
          (t ≫ f.hom.hom)) * (s ≫ f.hom.hom) := by group
      _ = _ := by rw [hn']; group
  have hΦA : IsClosed (Φ.left '' A) :=
    isClosed_image_of_saturated Φ hΦopen (Scheme.Hom.surjective _) hA hsat
  have hJA : IsClosed (J.left '' (Φ.left '' A)) := J.left.isClosedEmbedding.isClosedMap _ hΦA
  have hY : IsClosed (mult.left '' (J.left '' (Φ.left '' A))) :=
    mult.left.isClosedEmbedding.isClosedMap _ hJA
  refine ⟨mult.left '' (J.left '' (Φ.left '' A)), hY, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨w₁, hw₁, rfl⟩ := exists_rationalPoint_of_mem_image mult hJA y hy
    obtain ⟨w₂, hw₂, rfl⟩ := exists_rationalPoint_of_mem_image J hΦA w₁ hw₁
    obtain ⟨z, hz, rfl⟩ := exists_rationalPoint_of_mem_image Φ hA w₂ hw₂
    obtain ⟨m, t, rfl⟩ : ∃ m t, z = lift m t := ⟨_, _, (lift_comp_fst_snd z).symm⟩
    obtain ⟨n, hn⟩ := (hmemV _).1 ((hmemA _).1 hz)
    refine ⟨(t ≫ f.hom.hom) * (n ≫ u.hom.hom), ?_⟩
    have hmu : m ≫ u.hom.hom = (t ≫ f.hom.hom) *
        ((n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom.hom)⁻¹) * (t ≫ f.hom.hom)⁻¹ := by
      rw [← hn, hα]
      group
    rw [hzy, hmu, hψf, MonObj.mul_comp]
    simp only [Category.assoc]
    group
  · rintro ⟨b, rfl⟩
    obtain ⟨n, t, rfl⟩ : ∃ (n : Pt ⟶ U.X) (t : Pt ⟶ T.X),
        b = (t ≫ f.hom.hom) * (n ≫ u.hom.hom) := by
      obtain ⟨w, hw⟩ : ∃ w, w ≫ mult = b⁻¹ := ⟨b⁻¹ ≫ inv mult, by simp⟩
      obtain ⟨m₀, t₀, rfl⟩ : ∃ m t, w = lift m t := ⟨_, _, (lift_comp_fst_snd w).symm⟩
      rw [comp_subgroupMultiplication] at hw
      refine ⟨m₀⁻¹, t₀⁻¹, ?_⟩
      rw [GrpObj.inv_comp, GrpObj.inv_comp, ← mul_inv_rev, hw, inv_inv]
    obtain ⟨n', hn'⟩ := hUe n
    obtain ⟨m, hm⟩ := hUconj (t ≫ f.hom.hom) (n * n'⁻¹)
    have hnn' : (n * n'⁻¹) ≫ u.hom.hom =
        (n ≫ u.hom.hom) * (n ≫ u.hom.hom ≫ e.hom.hom.hom)⁻¹ := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hn']
    have hzA : (lift m t).left pt ∈ A := by
      refine (hmemA _).2 ((hmemV _).2 ⟨n, ?_⟩)
      rw [hα, hm, hnn']
      group
    have heq : ((lift m t ≫ Φ) ≫ J) ≫ mult = ((t ≫ f.hom.hom) * (n ≫ u.hom.hom)) *
        (((t ≫ f.hom.hom) * (n ≫ u.hom.hom)) ≫ e.hom.hom.hom)⁻¹ := by
      rw [hzy, hψf, hm, hnn', MonObj.mul_comp]
      simp only [Category.assoc]
      group
    refine ⟨((lift m t ≫ Φ) ≫ J).left pt,
      ⟨(lift m t ≫ Φ).left pt, ⟨(lift m t).left pt, hzA, rfl⟩, rfl⟩, ?_⟩
    rw [← comp_left_apply, heq]

end Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed
