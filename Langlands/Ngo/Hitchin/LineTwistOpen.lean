import Langlands.Ngo.Hitchin.LineTwistSheaf

/-! # Dilation-invariant opens on twists by a line bundle -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

variable {Y : Scheme.{u}} {C Z W : Over Y} {D : LineBundle Y} {δ : Dilation C}

/-- Invariance of an open under the dilation action on every test scheme. -/
def Dilation.Stable (δ : Dilation C) (U : C.left.Opens) : Prop :=
  ∀ {Z : Over Y} (r : Γ(Z.left, ⊤)ˣ) (x : Z ⟶ C), (δ.act r x).left ⁻¹ᵁ U = x.left ⁻¹ᵁ U

/-- Each point of a test is in the image of an open immersion carrying a frame. -/
theorem exists_framed_neighborhood (D : LineBundle Y) (Z : Over Y) (z : Z.left) :
    ∃ (V : Over Y) (i : V ⟶ Z), IsOpenImmersion i.left ∧ Nonempty (LineFrame D V) ∧
      z ∈ Set.range i.left := by
  let y := Z.hom z
  let U := D.trivializingOpen y
  let V := Over.mk (pullback.fst Z.hom U.ι ≫ Z.hom)
  let i : V ⟶ Z := Over.homMk (pullback.fst Z.hom U.ι) rfl
  let q : V ⟶ Over.mk U.ι := Over.homMk (pullback.snd Z.hom U.ι) pullback.condition.symm
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback Z.hom U.ι)
    z ⟨y, D.mem_trivializingOpen y⟩ rfl
  exact ⟨V, i, inferInstanceAs (IsOpenImmersion (pullback.fst Z.hom U.ι)),
    ⟨(localFrame D y).restrict q⟩, v, hv⟩

namespace LineTwist

variable (T : LineTwist δ D) (U : C.left.Opens)

/-- Union of the open images of the locus in framed charts. -/
def twistOpen : T.bundle.left.Opens where
  carrier := {p | ∃ (V : Over Y) (x : V ⟶ T.bundle) (_ : IsOpenImmersion x.left)
    (e : LineFrame D V), p ∈ x.left '' ((T.chart e x).left ⁻¹ᵁ U : Set V.left)}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨V, x, h, e, hp⟩
    exact ⟨_, fun _ hq => ⟨V, x, h, e, hq⟩, x.left.isOpenMap _
      ((T.chart e x).left ⁻¹ᵁ U).isOpen, hp⟩

variable {U}

private theorem chart_mem_iff (h : δ.Stable U) (x : Z ⟶ T.bundle) (e : LineFrame D Z)
    (y : W ⟶ T.bundle) (d : LineFrame D W) (z : Z.left) (w : W.left)
    (he : x.left z = y.left w) : (T.chart e x).left z ∈ U ↔ (T.chart d y).left w ∈ U := by
  obtain ⟨v, hz, hw⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback x.left y.left) z w he
  let V := Over.mk (pullback.fst x.left y.left ≫ Z.hom)
  let i : V ⟶ Z := Over.homMk (pullback.fst x.left y.left) rfl
  let j : V ⟶ W := Over.homMk (pullback.snd x.left y.left) (by
    change _ = pullback.fst x.left y.left ≫ Z.hom
    rw [← Over.w x, ← Over.w y, pullback.condition_assoc])
  have eq : i ≫ x = j ≫ y := Over.OverMorphism.ext pullback.condition
  have H : (i ≫ T.chart e x).left ⁻¹ᵁ U = (j ≫ T.chart d y).left ⁻¹ᵁ U := by
    rw [T.chart_natural, T.chart_natural, eq, T.chart_change (d.restrict j) (e.restrict i), h]
  rw [← hz, ← hw]
  exact Iff.of_eq (congrArg (fun O : V.left.Opens => (v : V.left) ∈ O) H)

/-- On any framed test, inverse image of the twisted open is computed in that frame. -/
theorem preimage_twistOpen (h : δ.Stable U) (e : LineFrame D Z) (x : Z ⟶ T.bundle) :
    x.left ⁻¹ᵁ T.twistOpen U = (T.chart e x).left ⁻¹ᵁ U := by
  ext z
  constructor
  · rintro ⟨W, y, _, d, w, hw, he⟩
    exact (T.chart_mem_iff h y d x e w z he).mp hw
  · intro hz
    obtain ⟨W, i, hi, ⟨d⟩, w, hw⟩ := exists_framed_neighborhood D T.bundle (x.left z)
    exact ⟨W, i, hi, d, w, (T.chart_mem_iff h i d x e w z hw).mpr hz, hw⟩

/-- Framed tests determine the twisted open uniquely. -/
theorem twistOpen_unique (h : δ.Stable U) (V : T.bundle.left.Opens)
    (hv : ∀ {Z : Over Y} (e : LineFrame D Z) (x : Z ⟶ T.bundle),
      x.left ⁻¹ᵁ V = (T.chart e x).left ⁻¹ᵁ U) : V = T.twistOpen U := by
  ext p
  obtain ⟨Z, x, _, ⟨e⟩, z, rfl⟩ := exists_framed_neighborhood D T.bundle p
  change z ∈ x.left ⁻¹ᵁ V ↔ z ∈ x.left ⁻¹ᵁ T.twistOpen U
  rw [hv e x, T.preimage_twistOpen h e x]

/-- The scheme chart also identifies the restrictions of the opens. -/
theorem chartIso_twistOpen (h : δ.Stable U) (e : LineFrame D Z) :
    (T.chartIso e).hom.left ⁻¹ᵁ (pullback.fst C.hom Z.hom ⁻¹ᵁ U) =
      pullback.fst T.bundle.hom Z.hom ⁻¹ᵁ T.twistOpen U := by
  let V := (Over.pullback Z.hom).obj T.bundle
  let x := ((Over.mapPullbackAdj Z.hom).homEquiv V T.bundle).symm (𝟙 V)
  have eq := T.chartIso_apply e (𝟙 V)
  rw [Category.id_comp] at eq
  have eq' := congrArg ((Over.mapPullbackAdj Z.hom).homEquiv V C).symm eq
  rw [Equiv.symm_apply_apply] at eq'
  rw [← Scheme.Hom.comp_preimage]
  have hx : x.left = pullback.fst T.bundle.hom Z.hom :=
    Category.id_comp (pullback.fst T.bundle.hom Z.hom)
  rw [← hx, T.preimage_twistOpen h (e.restrict (testProjection Z V)) x, ← eq']
  rfl

end LineTwist
end Langlands.Ngo.Hitchin
