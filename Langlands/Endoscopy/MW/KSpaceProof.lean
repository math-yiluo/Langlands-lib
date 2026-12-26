import Langlands.Endoscopy.MW.KSpace

/-! # The real K-space laws and ordinary comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

variable {A : Component ℝ} {θ : A.G ≅ A.G} {c d : Cochain A}

theorem fixedImage_iff : FixedImage A θ c ↔ ∃ g, Descends A θ c g := by
  apply exists_congr
  intro g
  unfold Descends
  simp only [mul_assoc, eq_inv_mul_iff_mul_eq]

theorem fixedImage_origin (p : A.points) : FixedImage A (adjointAt θ p) c ↔ FixedImage A θ c := by
  let t := A.G.constantPoint p (barSpec ℝ)
  have ht (σ : Gamma) : galArrow σ ≫ t = t := A.G.constantPoint_naturality p _
  have he (σ : Gamma) : A.project (c σ) ≫ (adjointAt θ p).hom.hom.hom =
      t * (A.project (c σ) ≫ θ.hom.hom.hom) * t⁻¹ := by
    rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * t, fun σ => ?_⟩
    have h := hg σ
    rw [he] at h
    rw [MonObj.comp_mul, ht, mul_inv_rev]
    calc
      _ = t⁻¹ * (t * (A.project (c σ) ≫ θ.hom.hom.hom) * t⁻¹) * t := by group
      _ = _ := by rw [h]; simp only [mul_assoc]
  · rintro ⟨g, hg⟩
    refine ⟨g * t⁻¹, fun σ => ?_⟩
    rw [he, hg, MonObj.comp_mul, GrpObj.comp_inv, ht, mul_inv_rev, inv_inv]
    simp only [mul_assoc]

theorem fixedImage_of_same (h : Frame.SameImage A c d) (hd : FixedImage A θ d) :
    FixedImage A θ c := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨g, hg⟩ := fixedImage_iff.mp hd
  refine fixedImage_iff.mpr ⟨b⁻¹ * g * (b ≫ θ.hom.hom.hom), fun σ => ?_⟩
  have he := hg σ
  rw [hb, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc] at he
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  generalize A.project (c σ) = x at *
  generalize θ.hom.hom.hom = a at *
  generalize galArrow σ = s at *
  calc
    _ = b⁻¹ * (g * ((b ≫ a) * (x ≫ a) * (s ≫ b ≫ a)⁻¹)) * (s ≫ b ≫ a) := by group
    _ = _ := by rw [he]; group

namespace SpaceMaps
variable {I : Type} {C : I → Component ℝ} {f : Frame C}
  {α : ∀ i, (C i).G ≅ (C i).G} (s : SpaceMaps f α)

theorem transport_apply (i j : I) {T : RealTest} (a : T ⟶ barSpec ℝ) (x : T ⟶ (C j).G.X) :
    s.transport i j a x = (f.ψ i j).toFun a x * (a ≫ s.shift i j) := rfl

theorem compatible : s.Compatible := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j T U a b x
    rw [transport_apply, transport_apply, LocalGroupIso.naturality, Category.assoc, MonObj.comp_mul]
  · intro i j T a g x h
    rw [transport_apply, transport_apply, map_mul, map_mul, mul_assoc _ _ (a ≫ s.shift i j),
      s.intertwine]
    simp only [mul_assoc]
  · intro i j σ T a x
    let h := (C i).project (a ≫ f.u i j σ)
    have eq : (a ≫ s.shift i j) * (h ≫ (α i).hom.hom.hom) =
        h * (a ≫ galArrow σ ≫ s.shift i j) := by
      have ht := congrArg (fun z => a ≫ z) (s.descent i j σ)
      simpa only [h, Component.project, MonObj.comp_mul, Category.assoc] using ht
    change s.transport i j a x = h * s.transport i j (a ≫ galArrow σ) x * _
    rw [transport_apply, transport_apply, f.inner i j σ, MulAut.conj_apply, Category.assoc]
    change h * _ * h⁻¹ * _ = h * _ * (h ≫ (α i).hom.hom.hom)⁻¹
    rw [eq_mul_inv_iff_mul_eq, mul_assoc _ (a ≫ s.shift i j), eq]
    group
  · intro i j k T a x
    have hn := (f.ψ i j).naturality a (𝟙 _) (s.shift j k)
    rw [Category.comp_id] at hn
    rw [transport_apply, transport_apply, transport_apply, f.comp i j k, s.compose i j k,
      MonObj.comp_mul, ← hn, map_mul]
    simp only [mul_assoc]

end SpaceMaps

namespace KSpace
variable (K : KSpace)

theorem fixed (i j : K.family.Index) :
    FixedImage (K.family.component i) (K.θ i) (K.frame.u i j) :=
  fixedImage_iff.mpr ⟨_, K.maps.descent i j⟩

def indexClass (i j : K.family.Index) : FixedClasses (K.family.component i) (K.θ i) :=
  Quotient.mk (projectedSetoid _ _) ⟨K.frame.u i j, K.cocycle i j, K.fixed i j⟩

theorem indexClass_bijective (i : K.family.Index) : Function.Bijective (K.indexClass i) := by
  constructor
  · intro j k hjk
    have h : Frame.SameImage (K.family.component i) (K.frame.u i j) (K.frame.u i k) :=
      Quotient.exact hjk
    apply (K.enumerate i _ (K.cocycle i j) (K.fixed i j)).unique _ h
    exact ⟨1, fun σ => by rw [MonObj.comp_one, inv_one, one_mul, mul_one]⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h c =>
      obtain ⟨j, hj, _⟩ := K.enumerate i c.val c.property.1 c.property.2
      exact ⟨j, (Quotient.sound hj).symm⟩

/-- The indices project bijectively onto the fixed part of the simply connected image. -/
def indexEquiv (i : K.family.Index) : K.family.Index ≃ FixedClasses (K.family.component i) (K.θ i) :=
  Equiv.ofBijective (K.indexClass i) (K.indexClass_bijective i)

end KSpace

theorem kSpaceCoordinates : KSpaceCoordinatesStatement := by
  refine ⟨fun A θ c => ⟨fixedImage_iff, fun p => fixedImage_origin p⟩, fun K =>
    ⟨K.maps.compatible, fun i => ⟨K.indexEquiv i, fun j => ⟨⟨K.cocycle i j, K.fixed i j⟩, rfl⟩⟩,
      fun i c hc => ⟨K.enumerate i c hc, ?_⟩⟩⟩
  rintro ⟨j, hj, _⟩
  exact fixedImage_of_same hj (K.fixed i j)

theorem fixedImage_id (A : Component ℝ) (c : Cochain A) : FixedImage A (Iso.refl _) c := by
  refine ⟨1, fun σ => ?_⟩
  rw [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id, MonObj.comp_one, inv_one, one_mul, mul_one]

/-- Keep the same frame and all component identifications. -/
def ofOrdinary (G : LocalKGroup ℝ) (f : Frame G.component) (hf : f ∈ G.frames) : KSpace where
  family := G.toMultipleGroup
  frame := f
  member := hf
  θ _ := Iso.refl _
  maps := {
    shift _ _ := 1
    intertwine := by
      intro i j T a x
      simp only [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id, MonObj.comp_one, mul_one, one_mul]
    descent := by
      intro i j σ
      simp only [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id, MonObj.comp_one, one_mul, mul_one]
    compose := by intros; rw [map_one, one_mul] }
  cocycle := (G.isK f hf).1
  enumerate i c hc _ := (G.isK f hf).2 i c hc

private theorem changeCochain {G : MultipleGroup ℝ} {f e : Frame G.component}
    (hf : f ∈ G.frames) (he : e ∈ G.frames) (i j : G.Index) :
    ∃ b : barSpec ℝ ⟶ (G.component i).sc.X, ∀ σ,
      e.u i j σ = b * f.u i j σ * (galArrow σ ≫ b)⁻¹ := by
  obtain ⟨r, _, hr⟩ := G.isClass
  obtain ⟨g, _, hg⟩ := (hr f).mp hf
  obtain ⟨h, _, hh⟩ := (hr e).mp he
  refine ⟨h i j * (g i j)⁻¹, fun σ => ?_⟩
  rw [hg, hh, MonObj.comp_mul, GrpObj.comp_inv]
  group

private theorem changeImage {b : barSpec ℝ ⟶ A.sc.X}
    (h : ∀ σ, d σ = b * c σ * (galArrow σ ≫ b)⁻¹) (a : Cochain A) :
    Frame.SameImage A a c ↔ Frame.SameImage A a d := by
  have hp (σ : Gamma) : A.project (d σ) =
      A.project b * A.project (c σ) * (galArrow σ ≫ A.project b)⁻¹ := by
    unfold Component.project
    rw [h, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨A.project b * x, fun σ => ?_⟩
    rw [hp, hx, MonObj.comp_mul, mul_inv_rev]
    simp only [mul_assoc]
  · rintro ⟨x, hx⟩
    refine ⟨(A.project b)⁻¹ * x, fun σ => ?_⟩
    rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_rev, inv_inv]
    calc
      _ = (A.project b)⁻¹ * (A.project (d σ)) * (galArrow σ ≫ A.project b) := by rw [hp]; group
      _ = _ := by rw [hx]; simp only [mul_assoc]

/-- It suffices to check the ordinary K-condition for one member of a frame class. -/
theorem isK_of_member {G : MultipleGroup ℝ} {f : Frame G.component}
    (hf : f ∈ G.frames) (h : f.IsK) : G.IsK := by
  intro e he
  constructor
  · intro i j
    obtain ⟨b, hb⟩ := changeCochain (G := G) hf he i j
    refine ⟨e.locallyConstant i j, fun σ τ => ?_⟩
    have hστ : galArrow (σ * τ) = galArrow σ ≫ galArrow τ :=
      GaloisCocycle.arrow_mul ℝ (AlgebraicClosure ℝ) σ τ
    rw [hb, hb, hb, (h.1 i j).2, hστ, Category.assoc, MonObj.comp_mul, MonObj.comp_mul,
      GrpObj.comp_inv]
    group
  · intro i a ha
    have eq (j : G.Index) : Frame.SameImage (G.component i) a (f.u i j) ↔
        Frame.SameImage (G.component i) a (e.u i j) := by
      obtain ⟨b, hb⟩ := changeCochain (G := G) hf he i j
      exact changeImage hb a
    obtain ⟨j, hj, hu⟩ := h.2 i a ha
    exact ⟨j, (eq j).mp hj, fun k hk => hu k ((eq k).mpr hk)⟩

theorem ordinaryKSpace : OrdinaryKSpaceStatement := by
  constructor
  · intro G f hf
    exact ⟨ofOrdinary G f hf, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl⟩
  · intro K h
    apply isK_of_member (G := K.family) K.member
    refine ⟨K.cocycle, fun i c hc => K.enumerate i c hc ?_⟩
    rw [h.1 i]
    exact fixedImage_id _ _

theorem realKSpace : RealKSpaceStatement := ⟨kSpaceCoordinates, ordinaryKSpace⟩

end Langlands.Endoscopy.MW
