import Langlands.GroupScheme.TorsorEtaleExcision
import Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
import Mathlib.AlgebraicGeometry.Cover.Sigma

/-! # Local tests for elementary Nisnevich squares -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.AlgebraicSpace (fppfTopology)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {U D K T W V Y : Over S} {i : K ⟶ U} {j : K ⟶ D}

structure Square (i : K ⟶ U) (j : K ⟶ D) : Prop where
  opn : IsOpenImmersion U.hom
  et : Etale D.hom
  pb : IsPullback i.left j.left U.hom D.hom
  iso : IsIso (pullback.snd D.hom
    (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι)

lemma coverOfPoints (C : Sieve T)
    (h : ∀ x : T.left, ∃ (V : Over S) (p : V ⟶ T), C p ∧ Flat p.left ∧
      LocallyOfFinitePresentation p.left ∧ x ∈ Set.range p.left) : C ∈ fppfTopology S T := by
  choose V p hc hf hl hr using h
  let c := Scheme.Cover.mkOfCovers (P := @Flat ⊓ @LocallyOfFinitePresentation) T.left
    (fun x => (V x).left) (fun x => (p x).left) (fun x => ⟨x, hr x⟩) (fun x => ⟨hf x, hl x⟩)
  have hm : Sieve.ofArrows V p ∈ fppfTopology S T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact c.mem_grothendieckTopology
  apply (fppfTopology S).superset_covering _ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact hc

lemma hom_ext {C : Sieve T} (hC : C ∈ fppfTopology S T) {a b : T ⟶ Y}
    (h : ∀ {V : Over S} (f : V ⟶ T), C f → f ≫ a = f ≫ b) : a = b :=
  (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) _ hC).isSeparatedFor.ext
    (t₁ := a) (t₂ := b) (fun {_ f} => h f)

lemma glue {C : Sieve T} (hC : C ∈ fppfTopology S T)
    (P : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ Y) → Prop)
    (exist : ∀ {W : Over S} (f : W ⟶ T), C f → ∃! a, P f a)
    (nat : ∀ {W V : Over S} (f : W ⟶ T) (g : V ⟶ W) (a : W ⟶ Y), P f a → P (g ≫ f) (g ≫ a)) :
    ∃! a : T ⟶ Y, ∀ {V : Over S} (f : V ⟶ T), C f → P f (f ≫ a) := by
  let x : Presieve.FamilyOfElements (yoneda.obj Y) C.arrows :=
    fun _ f hf => (exist f hf).exists.choose
  have hx {W : Over S} (f : W ⟶ T) (hf : C f) : P f (x f hf) :=
    (exist f hf).exists.choose_spec
  have hc : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W V f g hf
    exact (exist (g ≫ f) (C.downward_closed hf g)).unique (hx _ (C.downward_closed hf g)) (nat f g _ (hx f hf))
  obtain ⟨a,ha,-⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj Y) _ hC x hc
  have ha' {V : Over S} (f : V ⟶ T) (hf : C f) : P f (f ≫ a) := by
    have e : f ≫ a = x f hf := ha _ hf
    rw [e]; exact hx f hf
  exact ⟨a, ha', fun b hb => hom_ext hC fun f hf => (exist f hf).unique (hb f hf) (ha' f hf)⟩

def pieces (U D T : Over S) : Sieve T where
  arrows W _ := Nonempty (W ⟶ U) ∨ Nonempty (W ⟶ D)
  downward_closed := by
    intro W V f h t
    rcases h with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
    · exact Or.inl ⟨t ≫ a⟩
    · exact Or.inr ⟨t ≫ b⟩

def split (U : Over S) (a b : T ⟶ D) : Sieve T where
  arrows V f := Nonempty (V ⟶ U) ∨ f ≫ a = f ≫ b
  downward_closed := by
    intro W V f h t
    rcases h with ⟨⟨u⟩⟩ | e
    · exact Or.inl ⟨t ≫ u⟩
    · exact Or.inr (by rw [Category.assoc, Category.assoc, e])

variable (s : Square i j)
include s

lemma uniq (a b : T ⟶ U) : a = b := by
  have := s.opn
  exact Over.OverMorphism.ext ((cancel_mono U.hom).mp ((Over.w a).trans (Over.w b).symm))

lemma covered (x : S) : x ∈ Set.range U.hom ∨ x ∈ Set.range D.hom := by
  have := s.opn
  let Z := (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι
  by_cases h : x ∈ Set.range U.hom
  · exact .inl h
  have hz : x ∈ Set.range Z := by
    rw [show Set.range Z = _ from Scheme.IdealSheafData.range_subschemeι _,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact h
  have : IsIso (pullback.snd D.hom Z) := s.iso
  obtain ⟨z,rfl⟩ := hz
  exact .inr ⟨pullback.fst D.hom Z (inv (pullback.snd D.hom Z) z), by
    rw [← Scheme.Hom.comp_apply, pullback.condition, ← Scheme.Hom.comp_apply,
      IsIso.inv_hom_id_assoc]⟩

lemma pieces_mem (T : Over S) : pieces U D T ∈ fppfTopology S T := by
  have := s.opn
  have := s.et
  apply coverOfPoints
  intro x
  rcases covered s (T.hom x) with hx|hx
  · let V := Over.mk (pullback.fst T.hom U.hom ≫ T.hom)
    exact ⟨V, Over.homMk (pullback.fst _ _) rfl,
      Or.inl ⟨Over.homMk (pullback.snd _ _) pullback.condition.symm⟩,
      inferInstanceAs (Flat (pullback.fst T.hom U.hom)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom U.hom)),
      (AlgebraicGeometry.Scheme.Pullback.range_fst T.hom U.hom).symm ▸ hx⟩
  · let V := Over.mk (pullback.fst T.hom D.hom ≫ T.hom)
    exact ⟨V, Over.homMk (pullback.fst _ _) rfl,
      Or.inr ⟨Over.homMk (pullback.snd _ _) pullback.condition.symm⟩,
      inferInstanceAs (Flat (pullback.fst T.hom D.hom)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom D.hom)),
      (AlgebraicGeometry.Scheme.Pullback.range_fst T.hom D.hom).symm ▸ hx⟩

/-- Two lifts to the neighbourhood are locally equal away from the open piece. -/
lemma split_mem (a b : T ⟶ D) : split U a b ∈ fppfTopology S T := by
  have := s.opn
  have := s.et
  let Z := (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι
  have : IsIso (pullback.snd D.hom Z) := s.iso
  let f := pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)
  let δ := pullback.diagonal D.hom
  have : IsOpenImmersion δ := by unfold δ; infer_instance
  apply coverOfPoints
  intro x
  by_cases h : T.hom x ∈ Set.range U.hom
  · let V := Over.mk (pullback.fst T.hom U.hom ≫ T.hom)
    refine ⟨V, Over.homMk (pullback.fst _ _) rfl,
      Or.inl ⟨Over.homMk (pullback.snd _ _) pullback.condition.symm⟩,
      inferInstanceAs (Flat (pullback.fst T.hom U.hom)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom U.hom)), ?_⟩
    change x ∈ Set.range (pullback.fst T.hom U.hom)
    rw [Scheme.Pullback.range_fst]; exact h
  have hz : T.hom x ∈ Set.range Z := by
    rw [show Set.range Z = _ from Scheme.IdealSheafData.range_subschemeι _,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact h
  let p := pullback.fst T.hom Z
  let q := pullback.snd T.hom Z
  have eq : p ≫ a.left = p ≫ b.left := by
    let l (d : T ⟶ D) := pullback.lift (p ≫ d.left) q (by
      rw [Category.assoc, Over.w]; exact pullback.condition)
    have e : l a = l b := (cancel_mono (pullback.snd D.hom Z)).mp (by simp [l])
    simpa only [l, pullback.lift_fst] using congrArg (· ≫ pullback.fst D.hom Z) e
  have ed : p ≫ f = (p ≫ a.left) ≫ δ := by
    apply pullback.hom_ext <;> simp [f, δ, eq]
  let r := pullback.fst f δ
  let V := Over.mk (r ≫ T.hom)
  refine ⟨V, Over.homMk r rfl, Or.inr (Over.OverMorphism.ext ?_),
    inferInstanceAs (Flat (pullback.fst f δ)),
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst f δ)), ?_⟩
  · change r ≫ a.left = r ≫ b.left
    have e : r ≫ f = pullback.snd f δ ≫ δ := pullback.condition
    have e₁ := congrArg (· ≫ pullback.fst D.hom D.hom) e
    have e₂ := congrArg (· ≫ pullback.snd D.hom D.hom) e
    simp [δ, f] at e₁ e₂
    exact e₁.trans e₂.symm
  · change x ∈ Set.range (pullback.fst f δ)
    rw [Scheme.Pullback.range_fst]
    have : x ∈ Set.range p := by unfold p; rw [Scheme.Pullback.range_fst]; exact hz
    obtain ⟨y,rfl⟩ := this
    exact ⟨(p ≫ a.left) y, by rw [← Scheme.Hom.comp_apply, ← ed, Scheme.Hom.comp_apply]⟩

/-- A compatible pair of natural families with values in a scheme glues uniquely.
The diagonal test supplies the compatibility between two neighbourhood lifts. -/
lemma gluePair (l : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ U) → (W ⟶ Y))
    (r : ∀ {W : Over S}, (W ⟶ T) → (W ⟶ D) → (W ⟶ Y))
    (nl : ∀ {V W : Over S} (g : V ⟶ W) (f : W ⟶ T) (a : W ⟶ U),
      g ≫ l f a = l (g ≫ f) (g ≫ a))
    (nr : ∀ {V W : Over S} (g : V ⟶ W) (f : W ⟶ T) (a : W ⟶ D),
      g ≫ r f a = r (g ≫ f) (g ≫ a))
    (e : ∀ {W : Over S} (f : W ⟶ T) (a : W ⟶ U) (b : W ⟶ D), l f a = r f b) :
    ∃! y : T ⟶ Y, (∀ {W : Over S} (f : W ⟶ T) (a : W ⟶ U), f ≫ y = l f a) ∧
      (∀ {W : Over S} (f : W ⟶ T) (b : W ⟶ D), f ≫ y = r f b) := by
  let P {W : Over S} (f : W ⟶ T) (z : W ⟶ Y) :=
    (∀ a : W ⟶ U, z = l f a) ∧ (∀ b : W ⟶ D, z = r f b)
  have h {W : Over S} (f : W ⟶ T) (hf : pieces U D T f) : ∃! z, P f z := by
    rcases hf with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
    · exact ⟨l f a, ⟨fun a' => by rw [uniq s a a'], e f a⟩, fun _ h => h.1 a⟩
    · refine ⟨r f b, ⟨fun a => (e f a b).symm, fun c => ?_⟩, fun _ h => h.2 b⟩
      apply hom_ext (split_mem s b c)
      intro V g hg
      rw [nr, nr]
      rcases hg with ⟨⟨a⟩⟩ | he
      · exact (e _ a _).symm.trans (e _ a _)
      · rw [he]
  have hn {W V : Over S} (f : W ⟶ T) (g : V ⟶ W) (z : W ⟶ Y) (hz : P f z)
      (hf : pieces U D T f) : P (g ≫ f) (g ≫ z) := by
    obtain ⟨y,hy,hu⟩ := h (g ≫ f) ((pieces U D T).downward_closed hf g)
    suffices g ≫ z = y by rwa [this]
    rcases hf with ⟨⟨a⟩⟩ | ⟨⟨b⟩⟩
    · rw [hz.1 a, nl, hy.1 (g ≫ a)]
    · rw [hz.2 b, nr, hy.2 (g ≫ b)]
  obtain ⟨y,hy,hu⟩ := glue (pieces_mem s T) (Y := Y)
    (fun f z => pieces U D T f ∧ P f z)
    (fun f hf => by
      obtain ⟨z,hz,hu⟩ := h f hf
      exact ⟨z,⟨hf,hz⟩,fun w hw => hu w hw.2⟩)
    (fun f g z hz => ⟨(pieces U D T).downward_closed hz.1 g, hn f g z hz.2 hz.1⟩)
  exact ⟨y, ⟨fun f a => (hy f (.inl ⟨a⟩)).2.1 a, fun f b => (hy f (.inr ⟨b⟩)).2.2 b⟩,
    fun z hz => hu z (fun f hf => ⟨hf, hz.1 f, hz.2 f⟩)⟩

end Langlands.GroupScheme.FppfTorsor.Excision
