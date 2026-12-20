import Langlands.Ngo.LineGerbe
import Langlands.Ngo.Hitchin.RegularStabilizerProof
import Langlands.Ngo.TwistedRegularOrbitProof

/-! # The regular gerbe on the action groupoid in a line frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme Langlands.GroupScheme.SchemeAction Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
open Hitchin

section
variable {S : Scheme.{u}} {G : GroupScheme S} {V C W : Over S}
    {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}

/-- Pull the orbit cover back to an arbitrary regular field. -/
theorem SmoothSectionOrbit.local_translate (ho : SmoothSectionOrbit b ε U)
    (hi : b.IsInvariant χ) (hs : ε ≫ χ = 𝟙 C) (x : W ⟶ V) (hx : Set.range x.left ⊆ U) :
    ∃ (Z : Over S) (i : Z ⟶ W), Smooth i.left ∧ Surjective i.left ∧
      ∃ g : Z ⟶ G.X, b.act g (i ≫ x ≫ χ ≫ ε) = i ≫ x := by
  obtain ⟨hr, hsm, hsu⟩ := ho
  let f := liftToOpen U (sectionOrbit b ε) hr
  let y := liftToOpen U x hx
  let Z := Over.mk (pullback.fst y.left f.left ≫ W.hom)
  let i : Z ⟶ W := Over.homMk (pullback.fst y.left f.left) rfl
  let a : Z ⟶ G.X ⊗ C := Over.homMk (pullback.snd y.left f.left) (by
    rw [← Over.w f, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w y]
    rfl)
  have ha : a ≫ f = i ≫ y := Over.OverMorphism.ext pullback.condition.symm
  have he : a ≫ sectionOrbit b ε = i ≫ x := by
    rw [← liftToOpen_comp U (sectionOrbit b ε) hr, ← Category.assoc, ha, Category.assoc]
    exact congrArg (i ≫ ·) (liftToOpen_comp U x hx)
  have hχ : sectionOrbit b ε ≫ χ = snd G.X C := by
    rw [sectionOrbit, hi, Category.assoc, hs, Category.comp_id]
  refine ⟨Z, i, inferInstanceAs (Smooth (pullback.fst y.left f.left)),
    inferInstanceAs (Surjective (pullback.fst y.left f.left)), a ≫ fst G.X C, ?_⟩
  have hc : i ≫ x ≫ χ = a ≫ snd G.X C := by
    rw [← Category.assoc, ← he, Category.assoc, hχ]
  rw [← Category.assoc x, ← Category.assoc i, hc, Category.assoc, ← b.naturality]
  exact he

/-- Two fields with the same invariant become conjugate on a smooth cover. -/
theorem SmoothSectionOrbit.local_conjugate (ho : SmoothSectionOrbit b ε U)
    (hi : b.IsInvariant χ) (hs : ε ≫ χ = 𝟙 C) (x y : W ⟶ V)
    (hx : Set.range x.left ⊆ U) (hy : Set.range y.left ⊆ U) (he : x ≫ χ = y ≫ χ) :
    ∃ (Z : Over S) (i : Z ⟶ W), Smooth i.left ∧ Surjective i.left ∧
      ∃ g : Z ⟶ G.X, b.act g (i ≫ x) = i ≫ y := by
  obtain ⟨Z, i, hi₁, hi₂, g, hg⟩ := ho.local_translate hi hs x hx
  have hiy : Set.range (i ≫ y).left ⊆ U := by
    rintro _ ⟨z, rfl⟩
    exact hy ⟨i.left z, rfl⟩
  obtain ⟨Z', j, hj₁, hj₂, g', hg'⟩ := ho.local_translate hi hs (i ≫ y) hiy
  refine ⟨Z', j ≫ i, inferInstanceAs (Smooth (j.left ≫ i.left)),
    inferInstanceAs (Surjective (j.left ≫ i.left)), g' * (j ≫ g)⁻¹, ?_⟩
  rw [← Category.assoc x, he, Category.assoc y] at hg
  rw [Category.assoc i y] at hg'
  rw [Category.assoc, Category.assoc, ← hg, b.naturality, ← b.act_mul,
    inv_mul_cancel_right, hg']

end

namespace Hitchin.SquareAction

variable {S : Scheme.{u}} {G : GroupScheme S} {V C W : Over S}
  {U : V.left.Opens} {F : LineBundle S} (Q : SquareAction G V C)
  (M : LineTwist Q.space F) (N : LineTwist Q.base F)

private theorem local_lift (hu : Q.space.Stable U) (hs : Set.range Q.sectionMap.left ⊆ U)
    (c : W ⟶ N.bundle) (w : W.left) :
    ∃ (Z : Over S) (i : Z ⟶ W), IsOpenImmersion i.left ∧ w ∈ Set.range i.left ∧
      ∃ x : Z ⟶ M.bundle, Set.range x.left ⊆ M.twistOpen U ∧
        x ≫ Dilation.Equivariant.map Q.equivariant M N = i ≫ c := by
  obtain ⟨Z, i, hi, ⟨e⟩, hw⟩ := exists_framed_neighborhood F W w
  let x := (M.chart e).symm (N.chart e (i ≫ c) ≫ Q.sectionMap)
  have hx : M.chart e x = N.chart e (i ≫ c) ≫ Q.sectionMap := Equiv.apply_symm_apply _ _
  refine ⟨Z, i, hi, hw, x, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    change z ∈ x.left ⁻¹ᵁ M.twistOpen U
    rw [M.preimage_twistOpen hu e, hx]
    exact hs ⟨(N.chart e (i ≫ c)).left z, rfl⟩
  · apply (N.chart e).injective
    rw [Dilation.Equivariant.map_chart Q.equivariant, hx, Category.assoc,
      Q.section_comp, Category.comp_id]

private theorem local_arrow (hu : Q.space.Stable U)
    (ho : SmoothSectionOrbit Q.adjoint Q.sectionMap U) (x y : W ⟶ M.bundle)
    (hx : Set.range x.left ⊆ M.twistOpen U) (hy : Set.range y.left ⊆ M.twistOpen U)
    (he : x ≫ Dilation.Equivariant.map Q.equivariant M N =
      y ≫ Dilation.Equivariant.map Q.equivariant M N) (w : W.left) :
    ∃ (Z : Over S) (i : Z ⟶ W), Smooth i.left ∧ w ∈ Set.range i.left ∧
      ∃ g : Z ⟶ G.X, (Dilation.Commutes.action Q.commutes M).act g (i ≫ x) = i ≫ y := by
  obtain ⟨T, i, hi, ⟨e⟩, z, rfl⟩ := exists_framed_neighborhood F W w
  have hr (a : W ⟶ M.bundle) (ha : Set.range a.left ⊆ M.twistOpen U) :
      Set.range (M.chart e (i ≫ a)).left ⊆ U := by
    rintro _ ⟨t, rfl⟩
    change t ∈ (M.chart e (i ≫ a)).left ⁻¹ᵁ U
    rw [← M.preimage_twistOpen hu]
    exact ha ⟨i.left t, rfl⟩
  have hh : M.chart e (i ≫ x) ≫ Q.characteristic = M.chart e (i ≫ y) ≫ Q.characteristic := by
    rw [← Dilation.Equivariant.map_chart Q.equivariant M N,
      ← Dilation.Equivariant.map_chart Q.equivariant M N, Category.assoc, Category.assoc, he]
  obtain ⟨Z, j, hj, hj', g, hg⟩ := ho.local_conjugate Q.invariant Q.section_comp _ _
    (hr x hx) (hr y hy) hh
  obtain ⟨z', hz⟩ := j.left.surjective z
  refine ⟨Z, j ≫ i, inferInstanceAs (Smooth (j.left ≫ i.left)), ⟨z', ?_⟩, g, ?_⟩
  · exact congrArg i.left hz
  · apply (M.chart (e.restrict j)).injective
    rw [Dilation.Commutes.action_chart Q.commutes, Category.assoc, Category.assoc, ← M.chart_natural,
      ← M.chart_natural, hg]

/-- The gerbe conditions for a line twist of a regular orbit, even when the
line bundle has no chosen square root. -/
theorem gerbePresentation (hu : Q.space.Stable U)
    (ho : SmoothSectionOrbit Q.adjoint Q.sectionMap U)
    (hs : Q.adjoint.IsInvariantOpen U)
    {J : GroupScheme C.left} [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsCommMonObj J.X]
    {σ : Dilation ((Over.map C.hom).obj J.X)} (h : GroupDilation J Q.base σ)
    (E : LineTwist σ F) {A : StabilizerEvaluation Q.adjoint Q.characteristic J}
    (ha : A.IsRegularOn U) (H : A.Compatible Q.space σ) :
    (A.twist h E N H Q.equivariant M Q.commutes).IsGerbePresentation (M.twistOpen U) where
  invariant := Dilation.Commutes.invariant Q.commutes M N Q.equivariant Q.invariant
  stable := Dilation.Commutes.stableOpen Q.commutes M hu hs
  local_lift := Q.local_lift M N hu ho.range_section
  local_arrow := Q.local_arrow M N hu ho
  affine := inferInstance
  smooth := inferInstance
  comm := inferInstance
  band := ha.twist h E N hu H Q.equivariant M Q.commutes

end Hitchin.SquareAction

theorem lineGerbe : LineGerbeStatement.{u,v,w,z} := by
  intro k _ G _ p X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K q H hg F
  let Q := K.squareAction hg H.base H.lie
  have := H.affine
  have := H.smooth
  have := H.comm
  exact Q.gerbePresentation (scalarTwist Q.space F) (scalarTwist Q.base F)
    (K.regular_stable hg twistedRegularOrbit H.lie) (twistedRegularOrbit hg K).2.1 H.invariant
    (StabilizerEvaluation.groupDilation H.scaling_spec) (scalarTwist (.ofGm H.scaling) F)
    (StabilizerEvaluation.isRegularOn_ofSection H.equivariant H.iso)
    (StabilizerEvaluation.compatible_ofSection H.equivariant H.scaling_spec)

end Langlands.Ngo
