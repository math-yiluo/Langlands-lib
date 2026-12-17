import Langlands.GroupScheme.SectionExtensionEquivariance
import Langlands.GroupScheme.SectionStabilizerExtensionProof
import Langlands.GroupScheme.RelativeLevi.ModuliTrivialization

/-! # Equivariance by evaluation on a schematically dense orbit -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

open RelativeLevi SchemeAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R T : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}

private theorem conjugation_points {H : GroupScheme S} {i j : H ⟶ G}
    {V : Over S} (g : V ⟶ G.X)
    (h : (baseChange V.hom).map j = HomScheme.conjugationFamily i g) (z : V ⟶ H.X) :
    z ≫ j.hom.hom = g * (z ≫ i.hom.hom) * g⁻¹ := by
  apply (pulledBackPointEquiv G V).injective
  change pulledBackPoint G V _ = pulledBackPointHom G V _
  rw [← pulledBackPoint_comp, h, map_mul, map_mul, map_inv]
  change pulledBackPoint H V z ≫ ((baseChange V.hom).map i).hom.hom ≫
    (((baseChange V.hom).obj G).innerIso (pulledBackPoint G V g)).hom.hom.hom = _
  rw [← Category.assoc, comp_innerIso_hom, pulledBackPoint_comp]
  have hc : ((baseChange V.hom).obj G).constantPoint (pulledBackPoint G V g)
      (Over.mk (𝟙 V.left)) = pulledBackPoint G V g := by
    unfold constantPoint
    rw [show (Over.homMk (Over.mk (𝟙 V.left)).hom :
      Over.mk (𝟙 V.left) ⟶ Over.mk (𝟙 V.left)) = 𝟙 _ from rfl, Category.id_comp]
  rw [hc]
  rfl

private theorem baseChange_fst {B D : Scheme.{u}} (r : D ⟶ B) {H K : GroupScheme B} (u : H ⟶ K) :
    ((baseChange r).map u).hom.hom.left ≫ pullback.fst K.X.hom r =
      pullback.fst H.X.hom r ≫ u.hom.hom.left := by
  exact pullback.lift_fst _ _ _

private theorem fibreInclusion_fst (x : R ⟶ Z) :
    (fibreInclusion b x).hom.hom.left ≫ pullback.fst G.X.hom R.hom =
      pullback.fst (stabilizerGroup b).X.hom x.left ≫ (stabGroup b).left := by
  change (((baseChange x.left).map (stabilizerHom b)).hom.hom.left ≫
    (Descent.pullbackComparison Z.hom x.left R.hom x.w G).hom.hom.hom.left) ≫ _ = _
  rw [Category.assoc, Descent.pullbackComparison_hom_fst]
  rw [reassoc_of% (baseChange_fst x.left (stabilizerHom b))]
  exact congrArg (pullback.fst (stabilizerGroup b).X.hom x.left ≫ ·) (stabIncl_left_fst b)

private def fibreValue (x : R ⟶ Z) (p : T ⟶ R) (z : Over.mk p.left ⟶ (fibreGroup b x).X) :
    T ⟶ G.X :=
  (Over.isoMk (Iso.refl _) p.w : T ≅ (Over.map R.hom).obj (Over.mk p.left)).hom ≫
    baseChangePointsEquiv R.hom G _ (z ≫ (fibreInclusion b x).hom.hom)

private theorem fibreValue_left (x : R ⟶ Z) (p : T ⟶ R)
    (z : Over.mk p.left ⟶ (fibreGroup b x).X) :
    (fibreValue x p z).left =
      z.left ≫ pullback.fst (stabilizerGroup b).X.hom x.left ≫ (stabGroup b).left := by
  unfold fibreValue
  rw [Over.comp_left, baseChangePointsEquiv_left, Over.comp_left, Category.assoc,
    fibreInclusion_fst]
  exact Category.id_comp _

private theorem IsCanonicalTransport.on_points {x y : R ⟶ Z} {e : fibreGroup b x ≅ fibreGroup b y}
    (he : IsCanonicalTransport b x y e) (p : T ⟶ R) (g : T ⟶ G.X)
    (hg : b.act g (p ≫ x) = p ≫ y) (z : Over.mk p.left ⟶ (fibreGroup b x).X) :
    fibreValue y p (z ≫ e.hom.hom.hom) = g * fibreValue x p z * g⁻¹ := by
  let V := Over.mk p.left
  let a : T ≅ (Over.map R.hom).obj V := Over.isoMk (Iso.refl _) p.w
  let E := baseChangePointsEquiv R.hom G V
  let g' := E.symm (a.inv ≫ g)
  have hh : a.hom ≫ E g' = g := by simp [g']
  have hc : Carries b x y g' := by
    unfold Carries
    apply (cancel_epi a.hom).mp
    have ha : a.hom ≫ basePoint V = p := by ext1; exact Category.id_comp _
    rw [b.naturality, ← Category.assoc, ha, ← Category.assoc, ha]
    exact (congrArg (b.act · (p ≫ x)) hh).trans hg
  have hz := conjugation_points g' (he V g' hc) z
  change a.hom ≫ E ((z ≫ e.hom.hom.hom) ≫ (fibreInclusion b y).hom.hom) = _
  rw [Category.assoc, ← Grp.comp_hom_hom, hz, map_mul, map_mul, map_inv, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv, hh]
  rfl

variable {U : Z.left.Opens} {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}

private theorem extension_fst (i : R ⟶ Z)
    (e : (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b i)
    (hf : (baseChange i.left).map f =
      (Descent.pullbackComparison χ.left i.left (i ≫ χ).left rfl (fibreGroup b ε)).hom ≫ e.hom)
    (t : T ⟶ R)
    (z : Over.mk t.left ⟶ ((baseChange (i ≫ χ).left).obj (fibreGroup b ε)).X)
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = (t ≫ i).left ≫ χ.left)
    (hz : z.left ≫ pullback.fst (fibreGroup b ε).X.hom (i ≫ χ).left = j) :
    fibreValue i t (z ≫ e.hom.hom.hom) = sectionValue b χ ε f (t ≫ i) j hj := by
  let d := Descent.pullbackComparison χ.left i.left (i ≫ χ).left rfl (fibreGroup b ε)
  have he : e.hom = d.inv ≫ (baseChange i.left).map f := by rw [hf]; simp [d]
  have hl : z.left ≫ d.inv.hom.hom.left ≫ pullback.fst
      ((baseChange χ.left).obj (fibreGroup b ε)).X.hom i.left = pullback.lift j (t ≫ i).left hj := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact (congrArg (z.left ≫ ·) (Descent.pullbackComparison_inv_fst χ.left i.left
        (i ≫ χ).left rfl (fibreGroup b ε))).trans hz
    · have hcond := pullback.condition (f := ((baseChange χ.left).obj (fibreGroup b ε)).X.hom)
        (g := i.left)
      rw [Category.assoc, Category.assoc, pullback.lift_snd]
      have hh : z.left ≫ d.inv.hom.hom.left ≫
          ((baseChange i.left).obj ((baseChange χ.left).obj (fibreGroup b ε))).X.hom ≫ i.left =
          (t ≫ i).left := by
        rw [reassoc_of% d.inv.hom.hom.w, reassoc_of% z.w]; rfl
      exact (congrArg (fun a => z.left ≫ d.inv.hom.hom.left ≫ a) hcond).trans hh
  apply Over.OverMorphism.ext
  rw [fibreValue_left, Over.comp_left, he]
  change (z.left ≫ d.inv.hom.hom.left ≫ ((baseChange i.left).map f).hom.hom.left) ≫
      pullback.fst (stabilizerGroup b).X.hom i.left ≫ (stabGroup b).left =
    (pullback.lift j (t ≫ i).left hj ≫ f.hom.hom.left) ≫ (stabGroup b).left
  simp only [Category.assoc, reassoc_of% (baseChange_fst i.left f), ← hl]

private theorem IsSectionExtension.value_on_open (hf : IsSectionExtension b χ ε U f)
    (t : T ⟶ openSubscheme U) (g : T ⟶ G.X)
    (hg : b.act g (t ≫ openSubschemeι U ≫ χ ≫ ε) = t ≫ openSubschemeι U)
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = (t ≫ openSubschemeι U).left ≫ χ.left) :
    sectionValue b χ ε f (t ≫ openSubschemeι U) j hj =
      g * fibreValue ε ((t ≫ openSubschemeι U) ≫ χ) (Over.homMk j hj) * g⁻¹ := by
  obtain ⟨e, he, hfe⟩ := hf
  let i := openSubschemeι U
  let d := sectionFibreIso b χ ε i
  let z : Over.mk t.left ⟶ ((baseChange (i ≫ χ).left).obj (fibreGroup b ε)).X :=
    Over.homMk (pullback.lift j t.left (by rw [hj, Over.comp_left, Over.comp_left, Category.assoc]))
      (pullback.lift_snd _ _ _)
  have hz : z.left ≫ pullback.fst (fibreGroup b ε).X.hom (i ≫ χ).left = j :=
    pullback.lift_fst _ _ _
  have h := IsCanonicalTransport.on_points he t g hg (z ≫ d.hom.hom.hom)
  have h1 : (z ≫ d.hom.hom.hom) ≫ (d.symm ≪≫ e).hom.hom.hom = z ≫ e.hom.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom]
    simp
  have h2 : fibreValue (i ≫ χ ≫ ε) t (z ≫ d.hom.hom.hom) =
      fibreValue ε ((t ≫ i) ≫ χ) (Over.homMk j hj) := by
    apply Over.OverMorphism.ext
    rw [fibreValue_left, fibreValue_left, Over.comp_left]
    rw [Category.assoc]
    have hh := Descent.pullbackComparison_hom_fst ε.left (i ≫ χ).left (i ≫ χ ≫ ε).left
      (by simp only [Over.comp_left, Category.assoc]) (stabilizerGroup b)
    exact (congrArg (z.left ≫ ·) ((reassoc_of% hh) (stabGroup b).left)).trans
      ((reassoc_of% hz) _)
  change fibreValue i t ((z ≫ d.hom.hom.hom) ≫ (d.symm ≪≫ e).hom.hom.hom) =
    g * fibreValue (i ≫ χ ≫ ε) t (z ≫ d.hom.hom.hom) * g⁻¹ at h
  rw [h1, h2, extension_fst i e hfe t z j hj hz] at h
  exact h

private theorem IsSectionExtension.value_of_transporter (hf : IsSectionExtension b χ ε U f)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U)
    (x : T ⟶ Z) (g : T ⟶ G.X) (hg : b.act g (x ≫ χ ≫ ε) = x)
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left) :
    sectionValue b χ ε f x j hj =
      g * fibreValue ε (x ≫ χ) (Over.homMk j hj) * g⁻¹ := by
  have hr : Set.range x.left ⊆ U := by
    have he : lift g (x ≫ χ) ≫ sectionOrbit b ε = x := by
      rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, Category.assoc, hg]
    rw [← he, Over.comp_left]
    rintro _ ⟨a, rfl⟩
    exact hu ⟨(lift g (x ≫ χ)).left a, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : T ⟶ openSubscheme U, t ≫ openSubschemeι U = x :=
    ⟨_, liftToOpen_comp U x hr⟩
  apply hf.value_on_open
  simpa only [Category.assoc] using hg

/-- On the section itself, evaluation is the original inclusion into the group. -/
theorem IsSectionExtension.value_at_section (hf : IsSectionExtension b χ ε U f)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U) (hε : ε ≫ χ = 𝟙 C)
    (c : T ⟶ C) (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = (c ≫ ε).left ≫ χ.left) :
    (sectionValue b χ ε f (c ≫ ε) j hj).left =
      j ≫ pullback.fst (stabilizerGroup b).X.hom ε.left ≫ (stabGroup b).left := by
  have he : b.act 1 ((c ≫ ε) ≫ χ ≫ ε) = c ≫ ε := by
    rw [b.act_one, ← Category.assoc, Category.assoc c ε χ, hε, Category.comp_id]
  rw [hf.value_of_transporter hu _ _ he, inv_one, one_mul, mul_one, fibreValue_left]
  rfl

private theorem invariant_act (hχ : b.hom ≫ χ = snd G.X Z ≫ χ)
    (g : T ⟶ G.X) (x : T ⟶ Z) : b.act g x ≫ χ = x ≫ χ := by
  rw [SchemeAction.act, Category.assoc, hχ, lift_snd_assoc]

private theorem IsSectionExtension.equivariant_of_transporter (hf : IsSectionExtension b χ ε U f)
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hu : Set.range (sectionOrbit b ε).left ⊆ U)
    (g : T ⟶ G.X) (x : T ⟶ Z) (a : T ⟶ G.X) (ha : b.act a (x ≫ χ ≫ ε) = x)
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left)
    (hj' : j ≫ (fibreGroup b ε).X.hom = (b.act g x).left ≫ χ.left) :
    sectionValue b χ ε f (b.act g x) j hj' = g * sectionValue b χ ε f x j hj * g⁻¹ := by
  have hga : b.act (g * a) (b.act g x ≫ χ ≫ ε) = b.act g x := by
    rw [← Category.assoc, invariant_act hχ, Category.assoc, b.act_mul, ha]
  have hsame : fibreValue ε (b.act g x ≫ χ) (Over.homMk j hj') =
      fibreValue ε (x ≫ χ) (Over.homMk j hj) := by
    apply Over.OverMorphism.ext
    rw [fibreValue_left, fibreValue_left]
    rfl
  rw [hf.value_of_transporter hu _ _ hga, hf.value_of_transporter hu _ _ ha, hsame,
    mul_inv_rev]
  simp only [mul_assoc]

theorem sectionValue_naturality (p : R ⟶ T) (x : T ⟶ Z)
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left)
    (x' : R ⟶ Z) (j' : R.left ⟶ (fibreGroup b ε).X.left)
    (hj' : j' ≫ (fibreGroup b ε).X.hom = x'.left ≫ χ.left)
    (hx : p ≫ x = x') (he : p.left ≫ j = j') :
    p ≫ sectionValue b χ ε f x j hj = sectionValue b χ ε f x' j' hj' := by
  have hl : p.left ≫ pullback.lift j x.left hj = pullback.lift j' x'.left hj' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, he]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact congrArg Over.Hom.left hx
  apply Over.OverMorphism.ext
  change p.left ≫ (pullback.lift j x.left hj ≫ f.hom.hom.left) ≫ (stabGroup b).left =
    (pullback.lift j' x'.left hj' ≫ f.hom.hom.left) ≫ (stabGroup b).left
  simp only [Category.assoc, reassoc_of% hl]

private theorem equivariance_of_flat (hf : IsSectionExtension b χ ε U f)
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hu : Set.range (sectionOrbit b ε).left ⊆ U) [IsSeparated G.X.hom]
    [IsSchemeTheoreticallyDominant (sectionOrbit b ε).left] [QuasiCompact (sectionOrbit b ε).left]
    (g : T ⟶ G.X) (x : T ⟶ Z) [Flat x.left]
    (j : T.left ⟶ (fibreGroup b ε).X.left)
    (hj : j ≫ (fibreGroup b ε).X.hom = x.left ≫ χ.left)
    (hj' : j ≫ (fibreGroup b ε).X.hom = (b.act g x).left ≫ χ.left) :
    sectionValue b χ ε f (b.act g x) j hj' = g * sectionValue b χ ε f x j hj * g⁻¹ := by
  let o := sectionOrbit b ε
  let V := Over.mk (pullback.fst x.left o.left ≫ T.hom)
  let p : V ⟶ T := Over.homMk (pullback.fst x.left o.left) rfl
  let q : V ⟶ G.X ⊗ C := Over.homMk (pullback.snd x.left o.left)
    (by rw [← o.w, ← Category.assoc, ← pullback.condition, Category.assoc, x.w]; rfl)
  have hp : p ≫ x = q ≫ o := Over.OverMorphism.ext pullback.condition
  have ha : b.act (q ≫ fst G.X C) ((p ≫ x) ≫ χ ≫ ε) = p ≫ x := by
    rw [hp, Category.assoc, ← Category.assoc o, sectionOrbit_comp b χ ε hχ hε]
    exact (b.naturality q (fst G.X C) (snd G.X C ≫ ε)).symm
  have h1 : (p.left ≫ j) ≫ (fibreGroup b ε).X.hom = (p ≫ x).left ≫ χ.left := by
    rw [Category.assoc, hj, Over.comp_left, Category.assoc]
  have h2 : (p.left ≫ j) ≫ (fibreGroup b ε).X.hom =
      (b.act (p ≫ g) (p ≫ x)).left ≫ χ.left := by
    rw [← b.naturality, Over.comp_left, Category.assoc, Category.assoc, hj']
  apply SchematicHomEquality.over_hom_ext _ _ (pullback.fst x.left o.left)
  suffices p ≫ sectionValue b χ ε f (b.act g x) j hj' =
      p ≫ (g * sectionValue b χ ε f x j hj * g⁻¹) from congrArg Over.Hom.left this
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    sectionValue_naturality p _ j hj' _ _ h2 (b.naturality p g x) rfl,
    sectionValue_naturality p _ j hj _ _ h1 rfl rfl]
  exact hf.equivariant_of_transporter hχ hu _ _ _ ha _ h1 h2

/-- Test first on the product of the acting group and the pulled-back
section group, which is flat over the action space. -/
theorem sectionExtensionEquivariance : SectionExtensionEquivarianceStatement.{u} := by
  intro S G Z C _ _ b χ ε _ _ _ U hχ hε hu f hf T g x j hj hj'
  let J := fibreGroup b ε
  let q := pullback.snd J.X.hom χ.left
  let r := pullback.snd G.X.hom (q ≫ Z.hom)
  let V : Over S := Over.mk (r ≫ q ≫ Z.hom)
  let a : V ⟶ G.X := Over.homMk (pullback.fst G.X.hom (q ≫ Z.hom)) pullback.condition
  let y : V ⟶ Z := Over.homMk (r ≫ q) (Category.assoc _ _ _)
  let w := r ≫ pullback.fst J.X.hom χ.left
  have hw : w ≫ (fibreGroup b ε).X.hom = y.left ≫ χ.left := by
    change (r ≫ pullback.fst J.X.hom χ.left) ≫ J.X.hom = (r ≫ q) ≫ χ.left
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hw' : w ≫ (fibreGroup b ε).X.hom = (b.act a y).left ≫ χ.left := by
    exact hw.trans (congrArg Over.Hom.left (invariant_act hχ a y)).symm
  have : Flat y.left := inferInstanceAs (Flat (r ≫ q))
  have he := equivariance_of_flat hf hχ hε hu a y w hw hw'
  let u := pullback.lift j x.left hj
  have hq : u ≫ q = x.left := pullback.lift_snd _ _ _
  have hc : g.left ≫ G.X.hom = u ≫ q ≫ Z.hom := by rw [← Category.assoc, hq, g.w, x.w]
  let p : T ⟶ V := Over.homMk (pullback.lift g.left u hc)
    (by change pullback.lift g.left u hc ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc, ← hc, g.w])
  have ha : p ≫ a = g := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hr : p.left ≫ r = u := pullback.lift_snd _ _ _
  have hy : p ≫ y = x := Over.OverMorphism.ext (((reassoc_of% hr) q).trans hq)
  have hjw : p.left ≫ w = j := ((reassoc_of% hr) _).trans (pullback.lift_fst _ _ _)
  have hay : p ≫ b.act a y = b.act g x := by rw [b.naturality, ha, hy]
  have H := congrArg (p ≫ ·) he
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ha,
    sectionValue_naturality p _ w hw' _ _ hj' hay hjw,
    sectionValue_naturality p _ w hw _ _ hj hy hjw] at H
  exact H

end Langlands.GroupScheme.ActionStabilizer
