import Langlands.Ngo.Counting.CompletedOrbit
import Langlands.Ngo.Counting.CompletedActionProof
import Langlands.GroupScheme.StabilizerClosedSubgroup
import Langlands.GroupScheme.ConjugacyTransporter
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent of the completed transporter and comparison of conjugations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open GroupScheme GaloisPointComparison GaloisCocycle ActionStabilizer Endoscopy.StableOrbit
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

universe u

namespace CompletedOrbit

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    (b : SchemeAction G Z) (x y : Over.mk (𝟙 S) ⟶ Z)

section Stabilizer

private def changeId (U : Over S) : U ≅ (Over.map (𝟙 S)).obj U :=
  Over.isoMk (Iso.refl _) (by simp)

private theorem project (U : Over S)
    (g : U ⟶ ((GroupScheme.baseChange (𝟙 S)).obj G).X) :
    b.act (g ≫ (baseChangeIdIso G).hom.hom.hom) (toUnit U ≫ x) = toUnit U ≫ x ↔
      g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier U := by
  have he : (changeId U).hom ≫ basePoint (Z := Over.mk (𝟙 S)) U = toUnit U := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have hp : (changeId U).hom ≫ baseChangePointsEquiv (Over.mk (𝟙 S)).hom G U g =
      g ≫ (baseChangeIdIso G).hom.hom.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, baseChangeIdIso_hom_left]
    exact Category.id_comp _
  rw [mem_range_fibreInclusion_iff, ← cancel_epi (changeId U).hom, b.naturality,
    hp, ← Category.assoc, he]

private theorem represents [IsSeparated Z.hom] {T : GroupScheme S} (t : T ≅ fibreGroup b x) :
    ∃ i : T ⟶ G, (b.stabilizer x).IsRepresentedBy i := by
  let j := t.hom ≫ fibreInclusion b x
  have : Mono j.hom.hom := (IsClosedSubgroup.iso_comp t
    (isClosedSubgroup_fibreInclusion b x)).mono_overHom
  let e := (baseChangeIdIso G).hom.hom.hom
  have : IsIso e := inferInstanceAs (IsIso ((Grp.forget _).map (baseChangeIdIso G).hom))
  refine ⟨j ≫ (baseChangeIdIso G).hom, ?_, ?_⟩
  · exact inferInstanceAs (Mono (j.hom.hom ≫ e))
  ext U a
  obtain ⟨g, rfl⟩ : ∃ g, g ≫ e = a := ⟨a ≫ inv e, by simp⟩
  rw [b.mem_stabilizer, project, ← SubgroupFunctor.range_iso_comp t (fibreInclusion b x),
    SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [Grp.comp_hom_hom, ← Category.assoc, e, j, cancel_mono]

end Stabilizer

section Trivialization

variable {b x} {T : GroupScheme S} {i : T ⟶ G} (hi : (b.stabilizer x).IsRepresentedBy i)
    {W : Over S} {w : W ⟶ Z} (g : W ⟶ G.X) (hg : b.act g (toUnit W ≫ x) = w)

private theorem difference {U : Over S} (p q : U ⟶ G.X)
    (h : b.act p (toUnit U ≫ x) = b.act q (toUnit U ≫ x)) :
    p⁻¹ * q ∈ (b.stabilizer x).carrier U := by
  rw [b.mem_stabilizer, b.act_mul, ← h, ← b.act_mul, inv_mul_cancel, b.act_one]

include hi hg in
private theorem factor :
    ∃ a : pullback w (b.orbitMap x) ⟶ T.X,
      a ≫ i.hom.hom = (pullback.fst w (b.orbitMap x) ≫ g)⁻¹ * pullback.snd w (b.orbitMap x) := by
  rw [← SubgroupFunctor.mem_range, hi.2]
  apply difference
  rw [← b.comp_orbitMap, ← b.comp_orbitMap, ← pullback.condition, Category.assoc,
    b.comp_orbitMap, hg]

include hi hg in
private theorem smooth [Smooth T.X.hom] : Smooth (pullback.fst w (b.orbitMap x)).left := by
  have : Mono i.hom.hom := hi.1
  obtain ⟨a, ha⟩ := factor hi g hg
  let R := pullback w (b.orbitMap x)
  let r := pullback.fst w (b.orbitMap x)
  let p := fst W T.X
  let q := snd W T.X
  have ht : b.act (q ≫ i.hom.hom) (toUnit (W ⊗ T.X) ≫ x) = toUnit _ ≫ x := by
    rw [← b.mem_stabilizer, ← hi.2]
    exact ⟨q, rfl⟩
  have he : p ≫ w = ((p ≫ g) * (q ≫ i.hom.hom)) ≫ b.orbitMap x := by
    rw [b.comp_orbitMap, b.act_mul, ht, ← hg, b.naturality, comp_toUnit_assoc]
  let u := pullback.lift p ((p ≫ g) * (q ≫ i.hom.hom)) he
  let v := lift r a
  have hv : v ≫ u = 𝟙 R := by
    apply pullback.hom_ext
    · rw [Category.assoc, show u ≫ r = p from pullback.lift_fst _ _ _, Category.id_comp]
      exact lift_fst _ _
    · dsimp only [v, u, p, q, r]
      rw [Category.assoc, pullback.lift_snd, MonObj.comp_mul, lift_fst_assoc, ← Category.assoc,
        lift_snd, ha, mul_inv_cancel_left, Category.id_comp]
  have hu : u ≫ v = 𝟙 (W ⊗ T.X) := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [v, u, r, p]
      rw [Category.assoc, lift_fst, pullback.lift_fst, Category.id_comp]
    · dsimp only [v, u, p, q]
      rw [Category.assoc, lift_snd, Category.id_comp, ← cancel_mono i.hom.hom, Category.assoc,
        ha, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, pullback.lift_fst,
        pullback.lift_snd, inv_mul_cancel_left]
  let e : R ≅ W ⊗ T.X := ⟨v, u, hv, hu⟩
  have hf : e.hom ≫ fst W T.X = r := lift_fst _ _
  have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  have : Smooth (fst W T.X).left := inferInstanceAs (Smooth (pullback.fst W.hom T.X.hom))
  change Smooth r.left
  rw [← hf, Over.comp_left]
  infer_instance

end Trivialization

section Points

variable {F : Type u} [Field F] {H : GroupScheme (Spec (.of F))}
    {X : Over (Spec (.of F))} (a : SchemeAction H X)
    (s t : Over.mk (𝟙 (Spec (.of F))) ⟶ X)
    {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]

private theorem smoothPoint (K : Type u) [Field K] [Algebra F K] [IsSepClosed K]
    (R : Over (Spec (.of F))) [Smooth R.hom] [Nonempty R.left] :
    Nonempty (cover F K ⟶ R) := by
  let f := baseMap F K
  have : Surjective f := (fieldExtension_fpqc F K).1
  let Q := Over.mk (pullback.snd R.hom f)
  have : Smooth Q.hom := inferInstanceAs (Smooth (pullback.snd R.hom f))
  obtain ⟨w, _⟩ := (pullback.fst R.hom f).surjective (Classical.arbitrary R.left)
  have : Nonempty Q.left := ⟨w⟩
  obtain ⟨_, hw⟩ := (hasDenseRationalPoints_of_smooth_of_isSepClosed K Q).nonempty
  obtain ⟨z, _⟩ := Set.mem_iUnion.mp hw
  let v : Spec (.of K) ⟶ pullback R.hom f := z.left
  have hz : v ≫ pullback.snd R.hom f = 𝟙 _ := Over.w z
  have hv : (v ≫ pullback.fst R.hom f) ≫ R.hom = f := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.id_comp]
  exact ⟨Over.homMk (v ≫ pullback.fst R.hom f) hv⟩

private theorem lift [IsSepClosed K] {T : GroupScheme (Spec (.of F))} [Smooth T.X.hom]
    {i : T ⟶ H} (hi : (a.stabilizer s).IsRepresentedBy i)
    (g : H.affinePoints (CommAlgCat.of F L))
    (hg : a.act g (fixedSection L s).val = (fixedSection L t).val) :
    ∃ p : H.affinePoints (CommAlgCat.of F K),
      a.act p (fixedSection K s).val = (fixedSection K t).val := by
  let q := toUnit (cover F L)
  let o := a.orbitMap s
  let R := pullback t o
  have h : a.act g (toUnit (cover F L) ≫ s) = q ≫ t := hg
  have hu : Smooth (pullback.fst (q ≫ t) o).left := smooth hi g h
  obtain ⟨h₁,h₂,h₃⟩ := fieldExtension_fpqc F L
  have hf : Smooth (pullback.fst t o).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ((isPullback_pullback_comp q t o).map (Over.forget _)) ⟨⟨h₁,h₂⟩,h₃⟩ hu
  have : Smooth R.hom := by
    rw [← Over.w (pullback.fst t o)]
    change Smooth ((pullback.fst t o).left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact hf
  have eq : q ≫ t = g ≫ o := by unfold o; rw [a.comp_orbitMap, h]
  let m : cover F L ⟶ R := pullback.lift q g eq
  have : Nonempty R.left := ⟨m.left (IsLocalRing.closedPoint L)⟩
  obtain ⟨p⟩ := smoothPoint K R
  refine ⟨p ≫ pullback.snd t o, ?_⟩
  change a.act (p ≫ pullback.snd t o) (toUnit (cover F K) ≫ s) = toUnit (cover F K) ≫ t
  rw [← a.comp_orbitMap]
  change (p ≫ pullback.snd t o) ≫ o = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  have hq : p ≫ pullback.fst t o = toUnit (cover F K) := by
    apply Over.OverMorphism.ext
    simpa using Over.w (p ≫ pullback.fst t o)
  rw [hq]

end Points

section Conjugation

variable {b x} {T : CommGroupScheme S} {i : T.toGrp ⟶ G}
    (hi : (b.stabilizer x).IsRepresentedBy i)

include hi in
private theorem same {U : Over S} (p g h : U ⟶ G.X)
    (he : b.act g (toUnit U ≫ x) = b.act p (toUnit U ≫ x))
    (hh : b.act h (toUnit U ≫ x) = toUnit U ≫ x) :
    p * h * p⁻¹ = g * h * g⁻¹ := by
  have hd := difference g p he
  rw [← b.mem_stabilizer, ← hi.2, SubgroupFunctor.mem_range] at hh
  rw [← hi.2, SubgroupFunctor.mem_range] at hd
  have hc : g⁻¹ * p * h = h * (g⁻¹ * p) := by
    obtain ⟨u, hu⟩ := hh
    obtain ⟨v, hv⟩ := hd
    rw [← hu, ← hv, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  calc
    p * h * p⁻¹ = g * (g⁻¹ * p * h) * p⁻¹ := by group
    _ = g * h * g⁻¹ := by rw [hc]; group

include hi in
private theorem conjugate {V W : Over S} [Surjective V.hom] [Flat V.hom] [QuasiCompact V.hom]
    [Surjective W.hom] [Flat W.hom] [QuasiCompact W.hom]
    (p : V ⟶ G.X) (g : W ⟶ G.X)
    (hp : b.act p (toUnit V ≫ x) = toUnit V ≫ y)
    (hg : b.act g (toUnit W ≫ x) = toUnit W ≫ y)
    (h d : Over.mk (𝟙 S) ⟶ G.X) (hh : b.act h x = x) :
    toUnit V ≫ d = p * (toUnit V ≫ h) * p⁻¹ ↔
    toUnit W ≫ d = g * (toUnit W ≫ h) * g⁻¹ := by
  let v := fst V W
  let w := snd V W
  have : Epi v.left := Flat.epi_of_flat_of_surjective (pullback.fst V.hom W.hom)
  have : Epi w.left := Flat.epi_of_flat_of_surjective (pullback.snd V.hom W.hom)
  have : Epi v := Over.epi_of_epi_left v
  have : Epi w := Over.epi_of_epi_left w
  have h₁ := congrArg (fun z => v ≫ z) hp
  have h₂ := congrArg (fun z => w ≫ z) hg
  have h₃ := congrArg (fun z => toUnit (V ⊗ W) ≫ z) hh
  simp only [b.naturality, comp_toUnit_assoc] at h₁ h₂ h₃
  have eq := same hi (v ≫ p) (w ≫ g) (toUnit (V ⊗ W) ≫ h) (h₂.trans h₁.symm) h₃
  rw [← cancel_epi v, ← cancel_epi w]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_toUnit_assoc, eq]

end Conjugation

end CompletedOrbit

set_option maxHeartbeats 950000 in
/-- The orbit test allows arbitrary completed transporters. On the common
cover their difference from a geometric transporter centralizes the stabilizer. -/
theorem completedOrbit : CompletedOrbitStatement.{u} := by
  intro F _ _ _ _ G _ _ Z _ b x y T hT t K _ _ _ L A B
  have : Smooth T.toGrp.X.hom := hT.smooth
  obtain ⟨i, hi⟩ := CompletedOrbit.represents b x t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp⟩
    have h := CompletedOrbit.lift (K := SeparableClosure F) b x y hi p hp
    obtain ⟨Fr, hFr⟩ := (completedPoints F).1
    obtain ⟨j, hj, _⟩ := (completedPointDescent F G).1
    obtain ⟨g, _, hg⟩ := (((completedAction F G Z b x y j hj).2 T hT t).2 Fr hFr).mp h
    exact ⟨baseChangeCoeffEquiv F L G g, hg⟩
  · rintro ⟨g, hg⟩
    exact CompletedOrbit.lift b x y hi g hg
  · intro p hp g hg h d hh
    have hc (R : Type u) [Field R] [Algebra F R] :
        Surjective (cover F R).hom ∧ Flat (cover F R).hom ∧ QuasiCompact (cover F R).hom :=
      fieldExtension_fpqc F R
    obtain ⟨_, _, _⟩ := hc K
    obtain ⟨_, _, _⟩ := hc L
    exact CompletedOrbit.conjugate (V := cover F K) (W := cover F L) (T := T) y hi p g hp hg h d hh

end Langlands.Ngo.Counting
